module

public import Solution.CurrentWall

/-! Application of the local formulas off the support, including gradients and boundary traces at the end faces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

omit [IsManifold (Iₑ d) ∞ X] [MeasurableSpace X] in
theorem dt_zero (h : a =ᶠ[𝓝 z] 0) : dt a z = 0 := by
  rw [(dt_germ h).eq_of_nhds]
  simp [dt]

omit [IsManifold (Iₑ d) ∞ X] [MeasurableSpace X] [NormedSpace ℝ E] in
theorem slice_zero (h : W =ᶠ[𝓝 z] 0) : (fun x ↦ W (z.1,x)) =ᶠ[𝓝 z.2] 0 :=
  h.comp_tendsto (g := fun x ↦ (z.1,x)) (continuousAt_const.prodMk continuousAt_id).tendsto

omit [IsManifold (Iₑ d) ∞ X] in
theorem trace_zero (B : Body d X) (h : W =ᶠ[𝓝 z] 0) : traceD B W z = 0 := by
  let c := chartAt (Vec d) z.2
  have ht : Tendsto c.symm (𝓝 (c z.2)) (𝓝 z.2) := by
    simpa [c] using (c.symm.continuousAt (mem_chart_target _ _)).tendsto
  have he := (slice_zero h).comp_tendsto ht
  dsimp only [traceD,normalD]
  rw [he.fderiv_eq]
  simp [Function.comp_def]

omit [IsManifold (Iₑ d) ∞ X] in
theorem dot_zero (B : Body d X) (h : a =ᶠ[𝓝 z] 0) (g : ℝ × X → ℝ) :
    dot B a g z = 0 := by
  rw [dot,gradDot_congr_left B (slice_zero h)]
  simp [gradDot,Function.comp_def]

omit [IsManifold (Iₑ d) ∞ X] in
theorem G_zero (B : Body d X) (h : a =ᶠ[𝓝 z] 0) (g : ℝ × X → ℝ) :
    G B a g z = 0 := by rw [G,dot_zero B h,dt_zero h,zero_mul,sub_zero]

omit [IsManifold (Iₑ d) ∞ X] in
theorem power_zero (B : Body d X) (h : a =ᶠ[𝓝 z] 0) : power B a z = 0 := by
  rw [power,dot_zero B h,dt_zero h]; norm_num

theorem first_zero (B : Body d X) (h : a =ᶠ[𝓝 z] 0) (φ : ℝ × X → ℝ) (β : ℝ) :
    first B β φ a z = 0 := by
  have hh : G B a a =ᶠ[𝓝 z] 0 :=
    h.eventually_nhds.mono fun _ hk ↦ G_zero B hk _
  rw [first,quad,G_symm B (G B φ a) a,G_zero B h,G_zero B hh,G_zero B h]
  ring

omit [IsManifold (Iₑ d) ∞ X] [MeasurableSpace X] in
theorem conj_zero (h : a =ᶠ[𝓝 z] 0) (φ : ℝ × X → ℝ) (s : ℝ) :
    conj s φ a =ᶠ[𝓝 z] 0 := h.mono fun y hy ↦ by simp [hy]

end Lorentz

end RobustWave
