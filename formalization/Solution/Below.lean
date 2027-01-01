module

public import Solution.Clearance

/-! The lower angular cut and the gain from the point of maximal width. The support functional enforces the triangle constraints directly. -/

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

theorem Frame.above_bottom (D : Contact W b F) (hz : z ∈ F) : 0 < 1+P.Z z.2 := by
  have hn := D.norm_le hz
  have hl := (abs_le.mp ((P.Zle z.2).trans hn)).1
  by_contra! he
  have hZ : P.Z z.2 = -1 := by linarith
  have hY : P.Y z.2 = 0 := by
    have h := P.pyth z.2
    nlinarith [norm_nonneg z.2]
  have heq := P.expand z.2
  rw [hY,hZ,zero_smul,zero_add,neg_one_smul] at heq
  exact (D.inside hz).2.2 (heq ▸ P.bottom)

theorem Frame.below_estimate (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d+4) (hb : P.Z z.2 ≤ -P.shift d z.1)
    (Q : Separator P z.2 (loss 4 b z)) :
    Q.level * (1 + P.Z z.2) / 2 ≤ P.Y Q.n * P.Y z.2 ∧
    (-1/2 ≤ P.Z z.2 → (Q.level + (-P.Z z.2) * |P.Z Q.n|) / 5 ≤ P.Y Q.n * P.Y z.2) := by
  have hd := P.shift_pos d z.1
  have h₀ := P.shift_tiny L.dpos.le ht
  have ha := P.above_bottom D hz
  have hh := D.norm_le hz
  have hq := Q.pos
  have hs : P.shift d z.1 * P.h ≤ 1 * a := by
    rw [P.shift_h]
    have h : htWeight d z.1 ^ 2 ≤ 36 := by
      nlinarith [ht_pos d z.1,ht_le_six L.dpos.le ht]
    unfold δ
    linarith [mul_le_mul_of_nonneg_left h P.apos.le,P.apos]
  have he := Q.error hh hd.le zero_le_one hs (P.loss_le L ht hh)
  rw [one_mul] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (show 1-‖z.2‖ ≤ 1+P.Z z.2 by linarith [(abs_le.mp (P.Zle z.2)).1])
    (by positivity))
  have heq := Q.eq
  rw [P.inner_coords] at heq
  rcases le_total 0 (P.Z Q.n) with hn|hn
  · rw [abs_of_nonneg hn] at he ⊢
    have hsub := he.trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (norm_nonneg _)))
    have hl := mul_le_mul_of_nonneg_left hb hn
    have hg := mul_nonpos_of_nonneg_of_nonpos hn (show P.Z z.2 ≤ 0 by linarith)
    constructor
    · linarith [mul_nonpos_of_nonneg_of_nonpos hq.le (show P.Z z.2 ≤ 0 by linarith)]
    · intro _
      linarith
  · rw [abs_of_nonpos hn] at he' ⊢
    have hD : P.shift d z.1 * -P.Z Q.n ≤ Q.level :=
      (mul_le_mul_of_nonneg_left Q.edge hd.le).trans (mul_le_of_le_one_left hq.le (by linarith))
    have hg := mul_le_mul_of_nonneg_right hD ha.le
    have hh' := mul_le_mul_of_nonpos_right Q.edge (show P.Z z.2 ≤ 0 by linarith)
    have h₁ : Q.level * (1 + P.Z z.2) / 2 ≤ P.Y Q.n * P.Y z.2 := by
      linarith [mul_pos hq ha]
    refine ⟨h₁,fun hl ↦ ?_⟩
    linarith [mul_le_mul_of_nonneg_left hl hq.le]

theorem Frame.below (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d+4) (hb : P.Z z.2 ≤ -P.shift d z.1) :
    a/3 * (1+P.Z z.2) ≤ |P.Y z.2| ∧
    (-1/2 ≤ P.Z z.2 → 0 < P.Y z.2 → P.h * (-P.Z z.2) / 16 ≤ P.Y z.2) := by
  obtain ⟨Q⟩ := P.separator D hz (L.middle ht)
  obtain ⟨h₁,h₂⟩ := P.below_estimate D L hz ht hb Q
  have ha := P.above_bottom D hz
  have hp : 0 < P.Y Q.n * P.Y z.2 := (half_pos (mul_pos Q.pos ha)).trans_le h₁
  constructor
  · have hh : 0 < |P.Y Q.n| := abs_pos.mpr (left_ne_zero_of_mul hp.ne')
    apply le_of_mul_le_mul_left _ hh
    linarith [mul_le_mul_of_nonneg_right Q.transverse ha.le,
      show P.Y Q.n * P.Y z.2 ≤ |P.Y Q.n| * |P.Y z.2| by rw [← abs_mul]; exact le_abs_self _]
  · intro hz' hy
    have hh := pos_of_mul_pos_left hp hy.le
    have hZ : 0 ≤ -P.Z z.2 := by linarith [P.shift_pos d z.1]
    apply le_of_mul_le_mul_left _ hh
    linarith [h₂ hz',mul_le_mul_of_nonneg_right Q.peak hZ,
      mul_le_mul_of_nonneg_left (show -P.Z z.2 ≤ 1 by linarith) Q.pos.le,
      mul_nonneg hZ (abs_nonneg (P.Z Q.n)),Q.pos]

theorem Frame.off_cut (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d+4) (hb : P.Z z.2 ≤ -P.shift d z.1) : P.Y z.2 ≠ 0 :=
  abs_pos.mp ((mul_pos (div_pos P.apos (by norm_num : (0:ℝ) < 3))
    (P.above_bottom D hz)).trans_le (P.below D L hz ht hb).1)


end DiskUpper

end RobustWave
