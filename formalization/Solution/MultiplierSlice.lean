module

public import Solution.MultiplierTime

/-! Time integration of the multiplier pairing on the exact closed interval and estimation of both endpoint values. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
namespace RellichField
variable (R : RellichField B)

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]


def value (w : ℝ × X → Vec n) (t : ℝ) := ∫ x, R.pairing w (t,x) ∂B.vol

omit [SecondCountableTopology X] in
theorem value_bound (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (t : ℝ) :
    |R.value w t| ≤ R.K * smoothEnergy B 1 w t := by
  have hi : Integrable (fun x ↦ energyDensity B 1 w (t,x)) B.vol :=
    hB.vol_int ((hB.density_cont 1 hw).comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [value,smoothEnergy,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul R.K) ?_
  filter_upwards [hB.volumeFacts.ae_mem] with x hx
  rw [Real.norm_eq_abs]
  exact (R.endpoint_sum (space_reg hw t) (fun q ↦ dt w (t,q)) hx).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl)
      (zero_le_one.trans R.one))

theorem rate_integral (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (hb : 0 < b) :
    (∫ z, R.pairingRate w z ∂slab B.vol b) = R.value w b - R.value w (-b) := by
  have := hB.volumeFacts.finite
  have hi := hB.slab_int b (R.pairingRate_cont hB hw)
  have hf (t) : Integrable (fun x ↦ R.pairing w (t,x)) B.vol :=
    hB.vol_int ((R.pairing_cont hB hw).comp (continuous_const.prodMk continuous_id)).continuousOn
  have he := integrated_FTC (f := R.pairing w) (t := b) ⟨by linarith,le_rfl⟩ hi
    (.of_forall fun _ ↦ ((R.pairingRate_cont hB hw).comp
      (continuous_id.prodMk continuous_const)).continuousOn) (hf _) (hf _)
    (.of_forall fun x s _ ↦ R.pairing_deriv hw x s)
  rw [slab,integral_prod _ hi]
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he.symm))

theorem slice (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0) (hb : 0 < b) (ht : t ∈ J b) :
    (∫ x, R.c * ‖traceD B w (t,x)‖^2 ∂B.area) ≤
      ∫ x, R.pairingRate w (t,x) + 2*R.K * energyDensity B 1 w (t,x) +
        ‖waveOp B w (t,x)‖^2 ∂B.vol := by
  have HH := R.vector hB (smooth_test_at hw hz ht) (dt_test hw hz hb ht)
    (space_reg (dt_reg (dt_reg hw)) t)
  have h₁ : Continuous (fun x ↦ R.pairingRate w (t,x)) :=
    (R.pairingRate_cont hB hw).comp (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (fun x ↦ energyDensity B 1 w (t,x)) :=
    (hB.density_cont 1 hw).comp (continuous_const.prodMk continuous_id)
  have h₃ : Continuous (fun x ↦ ‖waveOp B w (t,x)‖^2) :=
    ((hB.waveOp_reg hw).continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2
  have h₄ : Continuous (fun x ↦ ‖dt w (t,x)‖^2 + jointPair B w w (t,x)) :=
    ((space_reg (dt_reg hw) t).continuous.norm.pow 2).add
      ((hB.jointPair_continuous hw hw).comp (continuous_const.prodMk continuous_id))
  have hp : 0 ≤ R.K := zero_le_one.trans R.one
  refine HH.trans (integral_mono
    (hB.vol_int ((h₁.add (continuous_const.mul h₄)).add h₃).continuousOn)
    (hB.vol_int ((h₁.add (continuous_const.mul h₂)).add h₃).continuousOn) (fun x ↦ ?_))
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl) (by positivity))) le_rfl

end RellichField

end RobustWave
