module

public import Solution.TimeBox
public import Solution.EdgeWeight
public import Solution.Retarded
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! A smooth cutoff on the time axis and the commutator formula for its causal primitive. -/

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

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {χ : SmoothBumpFunction (Iₛ d) z}

structure Temporal (b : ℝ) (χ : SmoothBumpFunction (Iₛ d) z) where
  τ : ℝ × X → ℝ
  reg : ContMDiff (Iₛ d) Iᵣ ∞ τ
  constant : ∀ t x y, τ (t,x) = τ (t,y)
  bound : ∀ x, τ x ∈ Icc (0:ℝ) 1
  one : ∀ x ∈ tsupport χ, τ =ᶠ[𝓝 x] 1
  zero : ∀ x, x.1 ∉ Ioo (-b) b → τ =ᶠ[𝓝 x] 0

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem temporal [T2Space X] (hb : ∀ x ∈ tsupport χ, x.1 ∈ Ioo (-b) b) :
    Nonempty (Temporal b χ) := by
  have hK := χ.hasCompactSupport.isCompact.image continuous_fst
  obtain ⟨f,hf,hb',h1,_,hs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_Ioo
    (image_subset_iff.mpr (fun x hx ↦ hb x hx))
  refine ⟨f ∘ Prod.fst,(contMDiff_iff_contDiff.mpr hf).comp contMDiff_fst,
    fun _ _ _ ↦ rfl,fun _ ↦ hb' (mem_range_self _),?_,?_⟩
  · exact fun x hx ↦ continuousAt_fst.eventually (h1 _ (mem_image_of_mem _ hx))
  · exact fun x hx ↦ continuousAt_fst.eventually
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x.1) hx))

namespace Temporal
variable (T : Temporal b χ) (l : ℝ)

def v (a : ℝ × X → ℝ) := retarded b l (T.τ * a)
def Y (B : Body d X) (a : ℝ × X → ℝ) :=
  box B (T.v l a) + (fun z ↦ 2*l * dt T.τ z) * a
def input (B : Body d X) (a : ℝ × X → ℝ) :=
  T.τ * box B a + (dt (dt T.τ) + fun z ↦ 2*l * dt T.τ z) * a

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem ends : Ends b T.τ := by
  intro t ht x
  exact (T.zero (t,x) (by rcases ht with rfl|rfl <;> simp)).eq_of_nhds

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem flat {x : ℝ × X} (hx : x ∈ tsupport χ) :
    T.τ x = 1 ∧ dt T.τ x = 0 ∧ dt (dt T.τ) x = 0 := by
  have he := dt_germ (T.one _ hx)
  exact ⟨(T.one _ hx).eq_of_nhds,he.eq_of_nhds.trans (by simp [dt]),
    (dt_germ he).eq_of_nhds.trans (by simp [dt])⟩

omit [MeasurableSpace X] in
theorem v_reg (ha : Reg d a) : Reg d (T.v l a) := retarded_reg (T.reg.mul ha) _ _

theorem Y_reg (hB : Admissible B) (ha : Reg d a) : Reg d (T.Y l B a) :=
  (box_reg hB (T.v_reg l ha)).add ((contMDiff_const.mul (dt_reg T.reg)).mul ha)

theorem input_reg (hB : Admissible B) (ha : Reg d a) : Reg d (T.input l B a) :=
  (T.reg.mul (box_reg hB ha)).add (((dt_reg (dt_reg T.reg)).add
    (contMDiff_const.mul (dt_reg T.reg))).mul ha)

omit [MeasurableSpace X] in
theorem dv (ha : Reg d a) :
    dt (T.v l a) = fun x ↦ l*((T.τ*a - T.v l a) x) :=
  funext (retarded_dt (T.reg.mul ha) _ _)

theorem box_cut (B : Body d X) (ha : Reg d a) (x : ℝ × X) :
    box B (T.τ*a) x = T.τ x * box B a x - dt (dt T.τ) x * a x - 2*dt T.τ x*dt a x := by
  have hs : spaceLap B (T.τ*a) x = T.τ x * spaceLap B a x := by
    have he : (fun y ↦ (T.τ * a) (x.1,y)) = (fun y ↦ T.τ x * a (x.1,y)) := by
      funext y
      rw [Pi.mul_apply,T.constant x.1 y x.2]
    rw [spaceLap,he,lap_scale B (space_reg ha x.1)]
    rfl
  rw [box,box,hs,dt2_mul T.reg ha]
  ring

theorem dY (hB : Admissible B) (ha : Reg d a) (x : ℝ × X) :
    dt (T.Y l B a) x = l * (T.input l B a x - T.Y l B a x) := by
  have hs := T.v_reg l ha
  have hτ : Reg d (fun z ↦ 2*l * dt T.τ z) := contMDiff_const.mul (dt_reg T.reg)
  have he : dt (T.Y l B a) x = dt (box B (T.v l a)) x + dt ((fun z ↦ 2*l * dt T.τ z)*a) x :=
    ((time_hasDeriv (box_reg hB hs) x.1 x.2).add
      (time_hasDeriv (hτ.mul ha) x.1 x.2)).deriv
  have hr : Reg d (T.τ*a - T.v l a) := (T.reg.mul ha).sub hs
  rw [he,dt_box hB hs,T.dv l ha,box_scale B hr,
    box_diff B (T.reg.mul ha) hs,dt_mul hτ ha,dt_scale (dt_reg T.reg)]
  simp only [Y,input,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,T.box_cut B ha]
  ring

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem v_initial (a : ℝ × X → ℝ) (x : X) : T.v l a (-b,x) = 0 := by
  simp [v,retarded,timePrimitive]

omit [IsManifold (Iₑ d) ∞ X] in
theorem v_wall (ha : ∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) :
    ∀ t, ∀ x ∈ frontier B.D, T.v l a (t,x) = 0 := by
  intro t x hx
  simp [v,retarded,timePrimitive,ha _ x hx]

theorem Y_initial (B : Body d X) (ha : Reg d a) (x : X) :
    T.Y l B a (-b,x) = 0 := by
  have h0 := T.zero (-b,x) (by simp)
  have hh : Reg d (T.τ*a - T.v l a) := (T.reg.mul ha).sub (T.v_reg l ha)
  have hl : spaceLap B (T.v l a) (-b,x) = 0 := by
    simp [spaceLap,T.v_initial,lap,hess]
  have h1 : T.τ (-b,x) = 0 := h0.eq_of_nhds
  simp only [Y,Pi.mul_apply,Pi.add_apply,box,hl,dt_zero h0]
  rw [T.dv l ha,dt_scale hh,dt_diff (T.reg.mul ha) (T.v_reg l ha)]
  simp [dt_mul T.reg ha,T.dv l ha,dt_zero h0,h1,T.v_initial]

end Temporal
end Lorentz

end RobustWave
