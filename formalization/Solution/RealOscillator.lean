module

public import Solution.LocalOperator

/-! Real oscillations with quarter-turns and the exact product identity at eikonal points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}


def tone (l q : ℝ) (m : ℕ) (f : Site d → ℝ) (z : Site d) :=
  cos (l * f z + q + m * (Real.pi/2))

theorem tone_succ (l q : ℝ) (m : ℕ) (f : Site d → ℝ) (z : Site d) :
    tone l q (m+1) f z = -sin (l * f z + q + m * (Real.pi/2)) := by
  rw [tone,Nat.cast_succ,add_mul,one_mul,←add_assoc,cos_add_pi_div_two]

theorem tone_two (l q : ℝ) (m : ℕ) (f : Site d → ℝ) :
    tone l q (m+2) f = -tone l q m f := by
  ext z
  rw [tone_succ l q (m+1),Nat.cast_succ,add_mul,one_mul,←add_assoc,sin_add_pi_div_two]
  rfl

theorem tone_reg (hf : Sm f) (l q : ℝ) (m : ℕ) : Sm (tone l q m f) :=
  Real.contDiff_cos.comp (((contDiff_const.mul hf).add contDiff_const).add contDiff_const)

theorem tone_df (hf : Sm f) (l q : ℝ) (m : ℕ) (u : Site d) :
    δ u (tone l q m f) = l • (tone l q (m+1) f * δ u f) := by
  ext z
  have hg := ((((hf.differentiable (by simp) z).hasFDerivAt.const_mul l).add_const q).add_const
    ((m:ℝ)*(Real.pi/2))).cos
  change fderiv ℝ (tone l q m f) z u = l * (tone l q (m+1) f z * δ u f z)
  rw [tone_succ,show fderiv ℝ (tone l q m f) z = _ from hg.fderiv]
  simp only [smul_apply,smul_eq_mul,δ]
  ring

theorem tone_second (hf : Sm f) (l q : ℝ) (m : ℕ) (u v z : Site d) :
    δ u (δ v (tone l q m f)) z = l * tone l q (m+1) f z * δ u (δ v f) z -
    l^2 * tone l q m f z * δ u f z * δ v f z := by
  have hh : Sm (tone l q (m+1) f * δ v f) :=
    (tone_reg hf _ _ _).mul (δ_reg hf _)
  rw [tone_df hf,Select.dir_smul hh,δ_mul (tone_reg hf _ _ _) (δ_reg hf _),
    tone_df hf l q (m+1),tone_two]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem Operator.form_tone (P : Operator d) (hf : Sm f) (l q : ℝ) (m : ℕ) (a : Site d → ℝ)
    (z : Site d) : P.form a (tone l q m f) z = l * tone l q (m+1) f z * P.form f a z := by
  rw [P.swap]
  simp only [form,tone_df hf,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem Operator.box_tone (P : Operator d) (hf : Sm f) (l q : ℝ) (m : ℕ) (z : Site d) :
    P.box (tone l q m f) z = l * tone l q (m+1) f z * P.box f z -
      l^2 * tone l q m f z * P.form f f z := by
  simp only [box,form,tone_second hf]
  simp only [tone_df hf,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    mul_add,Finset.mul_sum]
  simp only [mul_left_comm,mul_assoc]
  ring

def Operator.transport (P : Operator d) (f a : Site d → ℝ) (z : Site d) :=
  P.box f z * a z + 2 * P.form f a z

theorem Operator.apply_tone (hf : Sm f) (ha : Sm a) (he : P.form f f z = 0)
    (l q : ℝ) (m : ℕ) (V : Site d → ℝ) :
    P.defect V (a * tone l q m f) z =
      tone l q m f z * P.defect V a z + l * tone l q (m+1) f z * P.transport f a z := by
  rw [P.product ha (tone_reg hf _ _ _),P.box_tone hf,P.form_tone hf,he,transport]
  ring

end Rays.Waves

end RobustWave
