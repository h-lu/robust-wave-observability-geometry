module

public import Solution.FaceExponent

/-! A closed derivative recurrence and the uniform comparison of every inverse-height moment with the leading weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Coat

open Real Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {l x y k a b t s J μ M L K : ℝ} {j : ℕ}


theorem moment_nonneg (l : ℝ) (j : ℕ) (x : ℝ) : 0 ≤ moment l j x := by
  rcases le_or_gt x 0 with h|h
  · simp [moment,mask_zero h]
  exact mul_nonneg (by positivity) (mask_nonneg ..)

theorem recurrence (hl : 0 < l) (j : ℕ) (x : ℝ) :
    HasDerivAt (moment l j) (2*l*(moment l (j+2) x + moment l (j+3) x) -
      j*moment l (j+1) x) x := by
  rcases le_or_gt x 0 with hx|hx
  · have he (k : ℕ) : moment l k x = 0 := by simp [moment,mask_zero hx]
    have hm : IsLocalMin (moment l j) x :=
      Eventually.of_forall fun y ↦ (he j).le.trans (moment_nonneg ..)
    simp only [he,add_zero,mul_zero,sub_zero]
    exact (hm.hasDerivAt_eq_zero ((moment_reg hl j).differentiable (by simp) x).hasDerivAt) ▸
      ((moment_reg hl j).differentiable (by simp) x).hasDerivAt
  have hi := hasDerivAt_inv hx.ne'
  have hd := ((hi.const_add 1).pow 2).const_mul (-l)
  have hh := (hi.pow j).mul hd.exp
  have he : moment l j =ᶠ[𝓝 x] fun y ↦ y⁻¹ ^ j * value l y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact congr_arg _ (mask_pos hy)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hh using 1
  · rfl
  unfold moment
  rw [mask_pos hx]
  unfold value rank
  cases j <;> simp <;> ring

theorem compare (hl : 1 ≤ l) (hx : 0 < x) (hy : y ≤ x) (j : ℕ) :
    moment l j y ≤ (j.factorial:ℝ) * (rank x)^j * exp 1 * value l x := by
  have hr := rank_gt hx
  have hp : 0 < rank x := by linarith
  rcases le_or_gt y 0 with hy₀|hy₀
  · rw [moment,mask_zero hy₀,mul_zero,value]; positivity
  let z := rank y - rank x
  have hz : 0 ≤ z := sub_nonneg.mpr (add_le_add_right (inv_anti₀ hy₀ hy) _)
  have he : y⁻¹ ≤ rank x*(1+z) := by
    have hh := mul_le_mul_of_nonneg_right hr.le hz
    have ha : rank x + z = 1 + y⁻¹ := by unfold z rank; ring
    linarith
  have hm : 1+z ≤ l*(rank y^2-rank x^2) + 1 := by
    rw [sq_sub_sq]
    have hh : z ≤ z*(rank y+rank x) := le_mul_of_one_le_right hz
      (by linarith [rank_gt hy₀])
    exact by linarith [hh.trans (le_mul_of_one_le_left (hz.trans hh) hl)]
  have hz' : 0 ≤ 1+z := by positivity
  have hfac := (div_le_iff₀ (by positivity : 0 < (j.factorial:ℝ))).mp
    (pow_div_factorial_le_exp _ hz' j)
  rw [moment,mask_pos hy₀]
  unfold value
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he j)
    (exp_pos _).le).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac
    (by positivity : 0 ≤ rank x^j)) (exp_pos _).le).trans
  rw [show rank x^j*(exp (1+z)*j.factorial)*exp (-l*rank y^2) =
    (j.factorial:ℝ)*rank x^j*(exp (1+z)*exp (-l*rank y^2)) by ring,←exp_add]
  rw [mul_assoc _ (exp 1),←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end Rays.Coat

end RobustWave
