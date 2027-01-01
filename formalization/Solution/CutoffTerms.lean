module

public import Solution.FilterBounds

/-! The derivatives of a cutoff vanish off its closed transition region. Each value on that region is compared with the second weight. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

def cut (χ : SmoothBumpFunction (Iₛ d) z) (a : ℝ × X → ℝ) := (χ : ℝ × X → ℝ) * a

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem cut_reg (χ : SmoothBumpFunction (Iₛ d) z) (ha : Reg d a) : Reg d (cut χ a) :=
  χ.contMDiff.mul ha

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] in
@[simp] theorem cut_apply (χ : SmoothBumpFunction (Iₛ d) z) (a : ℝ × X → ℝ) (x : ℝ × X) :
    cut χ a x = χ x * a x := rfl

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem flat_off_edge (B : Body d X) {x : ℝ × X} (h : x ∉ edge χ) :
    dt χ x = 0 ∧ box B χ x = 0 ∧ ∀ a, G B χ a x = 0 := by
  obtain ⟨k,hk⟩ : ∃ k : ℝ, ⇑χ =ᶠ[𝓝 x] fun _ ↦ k := by
    by_cases hs : x ∈ tsupport χ
    · exact ⟨1,core_one (Classical.byContradiction fun he ↦ h ⟨hs,he⟩)⟩
    exact ⟨0,notMem_tsupport_iff_eventuallyEq.mp hs⟩
  have hx : (fun y ↦ χ (x.1,y)) =ᶠ[𝓝 x.2] fun _ ↦ k :=
    hk.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  have h0 : dt χ x = 0 := (dt_germ hk).eq_of_nhds.trans (by simp [dt])
  refine ⟨h0,?_,fun a ↦ ?_⟩
  · rw [box,spaceLap,lap_germ B hx,(dt_germ (dt_germ hk)).eq_of_nhds]
    simp [lap,hess,dt]
  · rw [G,dot,gradDot_congr_left B hx,h0]
    simp [gradDot,Function.comp_def]

omit [BorelSpace X] [SecondCountableTopology X] in
theorem check_product (B : Body d X) (ha : Reg d a) (χ : SmoothBumpFunction (Iₛ d) z)
    (x : ℝ × X) :
    box B (cut χ a) x = cut χ (box B a) x + a x*box B χ x + 2*G B χ a x :=
  box_mul B χ.contMDiff ha x

namespace EdgeWeight

variable (P : EdgeWeight C χ) (T : Temporal b χ)

theorem dtN (hB : Admissible B) (ha : Reg d a)
    (hs : 0 ≤ s) (ht : ∀ x ∈ J b ×ˢ B.D, |dt χ x| ≤ s) :
    N B b s C.φ (dt χ * a) ≤ s^2*N B b s P.θ a := by
  refine N_le hB C.pos.reg P.reg ((dt_reg χ.contMDiff).mul ha) ha ?_
  intro x hx
  rw [Pi.mul_apply,mul_pow]
  by_cases he : x ∈ edge χ
  · have h1 := mul_le_mul (wt_mono hs (P.high x he))
      (sq_le_sq.mpr ((ht x hx).trans (le_abs_self _))) (sq_nonneg _) (wt_nonneg _ _ _)
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (a x))]
  rw [(flat_off_edge B he).1]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _))

end EdgeWeight
end Lorentz

end RobustWave
