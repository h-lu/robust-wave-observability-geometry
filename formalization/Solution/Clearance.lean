module

public import Solution.Shift

/-! Support-plane proof of the radial clearance in (polarclear), with the moving origin displaced by a squared hyperbolic weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}
open scoped Real
variable (P : Frame W a) {y : Vec 2} {d r s u w : ℝ}

def Frame.R (d : ℝ) (z : ℝ × Vec 2) := ‖z.2 + P.shift d z.1 • P.j‖

theorem Frame.Rsq (d : ℝ) (z : ℝ × Vec 2) :
    P.R d z ^ 2 = P.Y z.2 ^ 2 + (P.Z z.2 + P.shift d z.1) ^ 2 := by
  rw [R,← P.pyth]
  simp

theorem Frame.Rle (d : ℝ) (z : ℝ × Vec 2) :
    P.R d z ≤ ‖z.2‖ + P.shift d z.1 := by
  have h := norm_add_le z.2 (P.shift d z.1 • P.j)
  rw [norm_smul,P.jn,mul_one,Real.norm_of_nonneg (P.shift_pos _ _).le] at h
  exact h

theorem Frame.Rge (d : ℝ) (z : ℝ × Vec 2) :
    ‖z.2‖ ≤ P.R d z + P.shift d z.1 := by
  have h := norm_sub_le (z.2 + P.shift d z.1 • P.j) (P.shift d z.1 • P.j)
  rw [add_sub_cancel_right,norm_smul,P.jn,mul_one,Real.norm_of_nonneg (P.shift_pos _ _).le] at h
  exact h

theorem Frame.Rnonneg (d : ℝ) (z : ℝ × Vec 2) : 0 ≤ P.R d z := norm_nonneg _

namespace Separator
variable {P} {E : ℝ} (Q : Separator P x E)
theorem norm_pos : 0 < ‖Q.n‖ := by
  apply norm_pos_iff.mpr
  intro hn
  have := Q.width
  norm_num [hn] at this

theorem pos : 0 < Q.level := (mul_pos P.apos Q.norm_pos).trans_le Q.ball
theorem transverse : a * |P.Y Q.n| ≤ Q.level :=
  (mul_le_mul_of_nonneg_left (P.Yle _) P.apos.le).trans Q.ball

theorem error {D f : ℝ} (hx : ‖x‖ ≤ 1) (hd : 0 ≤ D) (hf : 0 ≤ f)
    (hD : D * P.h ≤ f * a) (he : E ≤ δ * D * (1-‖x‖)) :
    E ≤ (f * Q.level + D * |P.Z Q.n|) / 100 * (1-‖x‖) := by
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx)
  have hl := mul_le_mul_of_nonneg_right hD (abs_nonneg (P.Y Q.n))
  have hu := mul_le_mul_of_nonneg_left Q.transverse hf
  have hs := mul_le_mul_of_nonneg_left Q.width hd
  unfold δ
  linarith

theorem shift_support (D : ℝ) : Q.level ≤ ‖Q.n‖ * ‖x + D • P.j‖ - D*P.Z Q.n + E := by
  have h := real_inner_le_norm Q.n (x + D • P.j)
  rw [inner_add_right,real_inner_smul_right,real_inner_comm P.j Q.n] at h
  change ⟪Q.n,x⟫ + D * P.Z Q.n ≤ _ at h
  linarith [Q.eq]

theorem edge_error {D : ℝ} (h : 0 ≤ D) :
    -D * P.Z Q.n + D * |P.Z Q.n| / 100 ≤ 2*D*Q.level := by
  rcases le_total 0 (P.Z Q.n) with he|he
  · rw [abs_of_nonneg he]
    nlinarith [Q.pos]
  · rw [abs_of_nonpos he]
    linarith [mul_le_mul_of_nonneg_left Q.edge h,mul_nonneg h Q.pos.le]
end Separator

theorem Frame.radial_clear (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d) : a * (1-htWeight d z.1 / 10) ≤ P.R d z := by
  have h₁ : |z.1| ≤ d+4 := by linarith
  obtain ⟨Q⟩ := P.separator D hz (L.middle h₁)
  have h := ht_pos d z.1
  have hD := P.shift_pos d z.1
  have hn := D.norm_le hz
  have h₀ : P.shift d z.1 * P.h ≤ htWeight d z.1 * a := by
    rw [P.shift_h]
    have hl := mul_le_mul_of_nonneg_left (sq_le h.le (ht_le ht)) (mul_pos δpos P.apos).le
    unfold δ at hl ⊢
    linarith [mul_pos h P.apos]
  have he := Q.error hn hD.le h.le h₀ (P.loss_le L h₁ hn)
  have he' := he.trans (mul_le_of_le_one_right
    (by have := Q.pos; positivity) (sub_le_self _ (norm_nonneg _)))
  have hs : P.shift d z.1 ≤ htWeight d z.1 / 100 := by
    have hl := P.shift_small ht
    unfold δ at hl
    linarith
  have hh := Q.shift_support (P.shift d z.1)
  change _ ≤ ‖Q.n‖ * P.R d z - _ + _ at hh
  apply le_of_mul_le_mul_left _ Q.norm_pos
  have hf : 0 ≤ 1 - htWeight d z.1 / 10 := by linarith [ht_le ht]
  linarith [mul_le_mul_of_nonneg_right Q.ball hf,
    mul_le_mul_of_nonneg_right hs Q.pos.le,Q.edge_error hD.le,mul_pos Q.pos h]


end DiskUpper

end RobustWave
