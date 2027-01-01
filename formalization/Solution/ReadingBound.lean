module

public import Solution.TangentControl

/-! Polynomial bounds for the reading and for differences of two readings from an operator norm estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Metric Real
open scoped NNReal
variable {d n : ℕ} {I J : Type*} {r s K L M : ℝ}

namespace Budget
variable {j k : Jet n} {z y : Flat n} {δ : ℝ}

def cost (M : ℝ) := 30+30*M+4*M^2

theorem ge (hM : 0 ≤ M) : M ≤ cost M := by unfold cost; nlinarith
theorem high (hM : 0 ≤ M) : 10 ≤ cost M := by unfold cost; nlinarith
theorem quad (hM : 0 ≤ M) : 4*M*M ≤ cost M := by unfold cost; nlinarith
theorem price (hM : 0 ≤ M) (h : L ≤ M) : Screen.price M L ≤ cost M := by
  unfold cost Screen.price
  nlinarith

theorem bounds (hj : ‖j‖ ≤ M) :
    ‖(reading j).row‖ ≤ cost M ∧ ‖(reading j).q‖ ≤ cost M := by
  have hm := (norm_nonneg _).trans hj
  refine ⟨(norm_fst_le j).trans (hj.trans (ge hm)),?_⟩
  rw [reading,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := (j.2.le_opNorm (flipT j.1.2)).trans (mul_le_mul ((norm_snd_le j).trans hj)
    (by rw [flip_norm]; exact (norm_snd_le j.1).trans ((norm_fst_le j).trans hj) : ‖flipT j.1.2‖ ≤ M)
    (norm_nonneg _) hm)
  linarith [quad hm,mul_self_nonneg M]

theorem difference_sq {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) (h : |u-v| ≤ δ) :
    |u^2-v^2| ≤ 2*M*δ := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le ..).trans (by linarith)) h (abs_nonneg _)
    (by linarith [abs_nonneg u])

theorem quad_diff (hz : ‖z‖ ≤ M) (hy : ‖y‖ ≤ M) (h : ‖z-y‖ ≤ δ) :
    |form z z-form y y| ≤ 4*M*δ := by
  have hh := difference_sq (by simpa using (norm_fst_le z).trans hz : |z.1| ≤ M)
    (by simpa using (norm_fst_le y).trans hy) (by simpa using (norm_fst_le (z-y)).trans h)
  have hd := difference_sq (by simpa using (norm_snd_le z).trans hz : |‖z.2‖| ≤ M)
    (by simpa using (norm_snd_le y).trans hy)
    ((abs_norm_sub_norm_le z.2 y.2).trans ((norm_snd_le (z-y)).trans h))
  rw [form_self,form_self,sub_sub_sub_comm]
  exact (abs_sub ..).trans (by linarith)

theorem q_diff (hj : ‖j‖ ≤ M) (hk : ‖k‖ ≤ M) (hd : ‖j-k‖ ≤ δ) :
    ‖(reading j).q - (reading k).q‖ ≤ 4*M*δ := by
  have hm := (norm_nonneg _).trans hj
  have hh := (norm_nonneg _).trans hd
  have he : (reading j).q - (reading k).q =
      (2:ℝ) • ((j-k).2 (flipT j.1.2) + k.2 (flipT (j-k).1.2)) := by
    simp only [Prod.fst_sub,Prod.snd_sub,flip_sub,map_sub,sub_apply,reading,smul_add,smul_sub]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := ((j-k).2.le_opNorm (flipT j.1.2)).trans
    (mul_le_mul ((norm_snd_le _).trans hd) ((flip_norm _).le.trans
      ((norm_snd_le j.1).trans ((norm_fst_le _).trans hj))) (norm_nonneg _) hh)
  have h₂ := (k.2.le_opNorm (flipT (j-k).1.2)).trans
    (mul_le_mul ((norm_snd_le _).trans hk) ((flip_norm _).le.trans
      ((norm_snd_le (j-k).1).trans ((norm_fst_le _).trans hd))) (norm_nonneg _) hm)
  linarith [(norm_add_le _ _).trans (add_le_add h₁ h₂)]

end Budget

end Select

end RobustWave
