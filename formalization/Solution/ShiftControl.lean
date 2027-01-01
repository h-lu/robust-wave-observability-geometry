module

public import Solution.ShiftWeight
public import Solution.ComponentTest

/-! Uniform graph-norm estimate by the Euclidean H² norm after flattening, with no support assumption on the smooth representative in Euclidean space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

variable [SecondCountableTopology X]
open Core

theorem axis_shift_norm {r : X → ℝ} (i : Fin n) (hr : ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ r)
    (hz : ∀ x ∈ frontier B.D, r x = 0) :
    ‖shift hB n (axisTest hB i hr hz)‖ = l2 B.vol (r - lap B r) := by
  have he := (axisTest hB i hr hz).shift_ae
  rw [← l2_norm_of_rep he.symm,axisTest_rep]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    ((Test.onAxis i hr hz).1.continuous.sub
      (hB.lap_smooth (Test.onAxis i hr hz).1).continuous).aestronglyMeasurable
    (hr.continuous.sub (hB.lap_smooth hr).continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  have h : lap B (onAxis i r) x = lap B r x • axis i :=
    lap_map B (ContinuousLinearMap.toSpanSingleton ℝ (axis i)) (hr x)
  rw [Pi.sub_apply,h,onAxis,← sub_smul,norm_smul,Piece.norm_unit_axis,mul_one,Pi.sub_apply]

namespace Plateau
variable (R : Plateau C)
local notation "D" => Wkp (volume : Measure V) ⊤ 2 2

omit [SecondCountableTopology X] in
theorem shifted_l2 (hB : Admissible B) {M K : ℝ}
    (hM : ∀ y ∈ C.K, areaFactor B C.P.ψ y ≤ M)
    (hw : ∀ y ∈ C.K, R.shiftFactor y ≤ K)
    (hf : ContDiff ℝ ∞ f) (hj : MemLp (twoJetNorm f) 2 (volume.restrict C.Ω)) :
    l2 B.vol (R.push f - lap B (R.push f)) ^ 2 ≤ M * K ^ 2 *
      l2 (volume.restrict C.Ω) (twoJetNorm f) ^ 2 := by
  have hc := (R.smooth hf).continuous.sub (hB.lap_smooth (R.smooth hf)).continuous
  rw [l2_sq (hB.volumeFacts.memLp hc.continuousOn _),
    C.restrict_integral hB (g := fun x ↦ ‖(R.push f - lap B (R.push f)) x‖ ^ 2) (hc.norm.pow 2) (fun x hx hn ↦ by
      simp only [R.shifted_off f hx hn,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow]),l2_sq hj,← integral_const_mul]
  apply integral_mono_of_nonneg _ (hj.norm.integrable_sq.const_mul _)
  · filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet] with y hy
    rw [mul_assoc M,← mul_pow]
    have hn := twoJetNorm_nonneg f y
    apply mul_le_mul _ _ (sq_nonneg _) ((C.factor_pos (C.sub hy)).le.trans (hM _ (C.sub hy)))
    · exact hM _ (C.sub hy)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Real.norm_eq_abs (twoJetNorm f y),abs_of_nonneg hn]
    exact (R.push_estimate hB (C.sub hy) hf).trans
      (mul_le_mul_of_nonneg_right (hw y (C.sub hy)) hn)
  · filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet] with y hy
    exact mul_nonneg (C.factor_pos (C.sub hy)).le (sq_nonneg _)

theorem shift_bound (hB : Admissible B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} (i : Fin n) (z : D) (f : V → ℝ)
      (hf : ContDiff ℝ ∞ f) (hz : ∀ y : V, y 0 = 0 → f y = 0),
      Wkp.value 2 z =ᵐ[volume] f →
      ‖shift hB n (axisTest hB i (R.smooth hf)
        (fun _ hx ↦ R.push_zero hB hz hx))‖ ≤ A * ‖z‖ := by
  obtain ⟨M,hM,h⟩ := C.factor_bound hB
  obtain ⟨K,hK,hw⟩ := R.shiftFactor_bound hB
  refine ⟨Real.sqrt (M * K^2) * 3,by positivity,fun {n} i z f hf hz he ↦ ?_⟩
  have hh := twoJetNorm_l2 (u := z) hf (ae_restrict_of_ae he)
  simp only [Opens.coe_top,Measure.restrict_univ] at hh
  have hs := l2_mono (Measure.restrict_le_self (s := (C.Ω : Set V))) hh.1
  rw [axis_shift_norm,mul_assoc]
  refine le_trans (b := Real.sqrt (M*K^2) * l2 (volume.restrict C.Ω) (twoJetNorm f)) ?_
    (mul_le_mul_of_nonneg_left (hs.trans hh.2) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _ _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact R.shifted_l2 hB h hw hf (hh.1.mono_measure Measure.restrict_le_self)

end Plateau

end RobustWave
