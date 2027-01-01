module

public import Solution.ModalWork

/-! A single shifted energy controls both choices of scale. Multiplying the negative-order energy by μ² makes every weight at most one and gives a common lower bound for the displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {ι : Type*} {μ k w X Q E : ℝ}

theorem modeEnergy_lower (hk : 1 ≤ k) (hw : 0 ≤ w) (μ x v : ℝ) :
    w * v^2 ≤ modeEnergy μ w k x v := by
  have h := sub_nonneg.mpr hk
  unfold modeEnergy
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hw

theorem modeEnergy_nonneg (hk : 1 ≤ k) (hw : 0 ≤ w) (μ x v : ℝ) :
    0 ≤ modeEnergy μ w k x v :=
  (mul_nonneg hw (sq_nonneg _)).trans (modeEnergy_lower hk hw _ _ _)

theorem modeWork_abs (hk : 1 ≤ k) (hw : w ∈ Icc (0:ℝ) 1)
    (x v f : ℝ) :
    μ * |modeWork μ w x v f| ≤ μ^2 * modeEnergy μ w k x v + (μ^2*x - f)^2 := by
  let q := μ^2*x - f
  have h : 2 * (μ * |v|) * |q| ≤ (μ * |v|)^2 + |q|^2 := by
    nlinarith only [sq_nonneg (μ*|v| - |q|)]
  calc
    _ = w * (2 * (μ * |v|) * |q|) := by
      simp only [modeWork,abs_mul,abs_of_nonneg hw.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
      unfold q
      ring
    _ ≤ w * ((μ * |v|)^2 + |q|^2) := mul_le_mul_of_nonneg_left h hw.1
    _ = μ^2 * (w*v^2) + w*q^2 := by rw [mul_pow,sq_abs,sq_abs]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (modeEnergy_lower hk hw.1 μ x v) (sq_nonneg _))
      (mul_le_of_le_one_left (sq_nonneg _) hw.2)

theorem weightedWork_sum_aux {κ a x v f : ι → ℝ} (hμ : 0 < μ) (hk : ∀ i, 1 ≤ κ i)
    (hw : ∀ i, a i ∈ Icc (0:ℝ) 1)
    (he : HasSum (fun i ↦ modeEnergy μ (a i) (κ i) (x i) (v i)) E)
    (hq : HasSum (fun i ↦ (μ^2*x i - f i)^2) Q) {C : ℝ} (hQ : μ^2*E + Q ≤ μ*C)
    (S : Finset ι) : |∑ i ∈ S, modeWork μ (a i) (x i) (v i) (f i)| ≤ C := by
  apply le_of_mul_le_mul_left _ hμ
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hμ.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ ↦ modeWork_abs (hk i) (hw i)
    (x i) (v i) (f i))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have h₁ := sum_le_hasSum S (fun i _ ↦ modeEnergy_nonneg (hk i) (hw i).1 μ (x i) (v i)) he
  have h₂ := sum_le_hasSum S (fun i _ ↦ sq_nonneg _) hq
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) h₂).trans hQ

theorem weightedWork_sum {κ a x v f : ι → ℝ} (hμ : 0 < μ) (hk : ∀ i, 1 ≤ κ i)
    (hw : ∀ i, a i ∈ Icc (0:ℝ) 1)
    (he : HasSum (fun i ↦ modeEnergy μ (a i) (κ i) (x i) (v i)) E)
    (hq : HasSum (fun i ↦ (μ^2*x i - f i)^2) Q) (hQ : Q ≤ 4*μ^2*E)
    (S : Finset ι) : |∑ i ∈ S, modeWork μ (a i) (x i) (v i) (f i)| ≤ 5*μ*E := by
  exact weightedWork_sum_aux hμ hk hw he hq (by linarith only [hQ]) S

end RobustWave
