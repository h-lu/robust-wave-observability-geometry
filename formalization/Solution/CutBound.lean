module

public import Solution.SquareBound
public import Solution.Commutator

/-! A bound for all lower-order terms using the first-order norm of the localizing state. Constants depend on the body and the cutoff, independently of component count. -/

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

variable {a g r : X → ℝ} {U : X → Vec n}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B}
open Core


def cutWeight (B : Body d X) (a : X → ℝ) (x : X) :=
  |a x| + |a x + lap B a x| + 2 * Real.sqrt (gradDot B a a x)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem cutWeight_cont (hB : Admissible B) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) :
    Continuous (cutWeight B a) :=
  (ha.continuous.abs.add (ha.continuous.add (hB.lap_smooth ha).continuous).abs).add
    (continuous_const.mul (hB.gradDot_smooth ha ha).continuous.sqrt)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem cutError_bound (B : Body d X) (a : X → ℝ) (i : Fin n) (hu : Test B U) (x : X) :
    |cutError B a (compReal i U) x| ≤ cutWeight B a x * (‖U x‖ + gradSize B U x) := by
  have he : |compReal i U x| ≤ ‖U x‖ :=
    (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)
  have hg : 0 ≤ gradSize B U x := Real.sqrt_nonneg _
  unfold cutError
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (grad_component_abs B hu.1 i a x) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  unfold cutWeight
  linarith only [mul_nonneg (abs_nonneg (a x)) (norm_nonneg (U x)),
    mul_nonneg (abs_nonneg (a x)) hg, mul_nonneg (abs_nonneg (a x + lap B a x)) hg,
    mul_nonneg (Real.sqrt_nonneg (gradDot B a a x)) (norm_nonneg (U x))]

omit [SecondCountableTopology X] in
theorem cut_constants (hB : Admissible B) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ B.D, |a x| ≤ C) ∧
      ∀ {n : ℕ} (i : Fin n) {u : X → Vec n}, Test B u →
        l2 B.vol (cutError B a (compReal i u)) ≤ C * (2 * h1 B u) := by
  obtain ⟨M,hM⟩ := hB.volumeFacts.compact.exists_bound_of_continuousOn
    (cutWeight_cont hB ha).continuousOn
  let C := |M|+1
  have hc : 0 < C := by unfold C; positivity
  have h (x) (hx : x ∈ B.D) : cutWeight B a x ≤ C :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))))
  refine ⟨C,hc,fun x hx ↦ ?_,fun {n} i {u} hu ↦ ?_⟩
  · exact le_trans (b := cutWeight B a x) (by unfold cutWeight; exact
      (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))) (h x hx)
  have hv := (hu.memLp hB.volumeFacts).norm
  have hg := hu.memLp_gradSize hB
  refine (l2_dominated (cutError_cont hB ha (compReal_smooth i hu.1)).aestronglyMeasurable
    (hv.add hg) hc.le ?_).trans ?_
  swap
  · apply mul_le_mul_of_nonneg_left _ hc.le
    refine (l2_triangle hv hg).trans ?_
    rw [l2_norm (hu.memLp hB.volumeFacts),two_mul]
    exact add_le_add (h1_dom_l2 _ _) (h1_dom_grad _ _)
  filter_upwards [hB.volumeFacts.ae_mem] with x hx
  have hh : 0 ≤ ‖u x‖ + gradSize B u x := add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [Pi.add_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hh]
  exact (cutError_bound B a i hu x).trans (mul_le_mul_of_nonneg_right (h _ hx) hh)

end RobustWave
