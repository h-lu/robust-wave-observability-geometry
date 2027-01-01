module

public import Solution.BandGrowth

/-! Real-variable depth bounds hold across changes of the active face and on either side of the physical wall. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Real Lorentz.Repair Packet
variable {ι : Type*} {R : Scale ι} {W : Weight R} {H D L M N : ι → ℝ} {c : Bool} {e : ℤ}
  {μ a b k l x y : ℝ} {n j m : ℕ}
variable {J z t σ K ν Ψ τ A u v : ℝ}
open Coat


def InBand (J x : ℝ) := 0 < x ∧ 1 ≤ J ∧ J ≤ Coat.rank x ∧ Coat.rank x ≤ J+1

def bandNo (j : ℕ) : ℝ := j + 1
def bandOf (x : ℝ) := ⌊Coat.rank x-1⌋₊

theorem bandNo_one (j : ℕ) : 1 ≤ bandNo j := by simp [bandNo]
theorem bandNo_pos (j : ℕ) : 0 < bandNo j := zero_lt_one.trans_le (bandNo_one j)
theorem in_band (hx : 0 < x) : InBand (bandNo (bandOf x)) x := by
  refine ⟨hx,bandNo_one _,?_,?_⟩
  · unfold bandNo bandOf
    linarith [Nat.floor_le (sub_nonneg.mpr (rank_gt hx).le)]
  · unfold bandNo bandOf
    linarith [Nat.lt_floor_add_one (Coat.rank x-1)]

theorem rank_mul (hx : 0 < x) : Coat.rank x * x = x+1 := by
  rw [Coat.rank,add_mul,one_mul,inv_mul_cancel₀ hx.ne']

theorem rank_sub (hx : 0 < x) (hy : 0 < y) :
    (Coat.rank x-Coat.rank y)*(x*y) = y-x := by
  unfold Coat.rank; field_simp; ring

theorem rank_pair (hx : 0 < x) (hy : 0 < y) (hh : y ≤ 2*x) :
    Coat.rank x ≤ 2*Coat.rank y := by
  have hi : x⁻¹ ≤ 2*y⁻¹ := by field_simp; linarith
  unfold Coat.rank; linarith

namespace InBand
variable (h : InBand J x)
include h

theorem pos : 0 < J := zero_lt_one.trans_le h.2.1
theorem low : 1 ≤ J*x := by
  have hl := mul_le_mul_of_nonneg_right h.2.2.2 h.1.le
  rw [rank_mul h.1] at hl
  linarith

theorem high (hx : x ≤ A) : J*x ≤ A+1 := by
  have hu := mul_le_mul_of_nonneg_right h.2.2.1 h.1.le
  rw [rank_mul h.1] at hu
  linarith

theorem close (he : J * |y-x| ≤ 1/2) : 0 < y ∧ y ≤ 2*x ∧ x ≤ 2*y := by
  have hh : |y-x| ≤ x/2 := le_of_mul_le_mul_left (by linarith [h.low]) h.pos
  have ⟨h₁,h₂⟩ := abs_le.mp hh
  exact ⟨by linarith [h.1],by linarith [h.1],by linarith⟩

theorem comparable (he : J * |y-x| ≤ 1/2) :
    0 < y ∧ J ≤ 2*Coat.rank y ∧ Coat.rank y ≤ 4*J := by
  obtain ⟨hy,h₁,h₂⟩ := h.close he
  exact ⟨hy,h.2.2.1.trans (rank_pair h.1 hy h₁),
    (rank_pair hy h.1 h₂).trans (by linarith [h.2.1,h.2.2.2])⟩

theorem score {u v : ℝ} (hp : (u=x ∧ v=y) ∨ (u=y ∧ v=x))
    (he : J * |y-x| ≤ 1/2) (hl : 0 < l)
    (hd : 12*l*J^3 * (v-u) ≤ 1) :
    l*(Coat.rank u^2 - Coat.rank v^2) ≤ 1 := by
  obtain ⟨hy,_,hh⟩ := h.close he
  have hx := h.1
  have hj := h.pos
  have hu := (h.comparable he).2.2
  obtain ⟨pu,pv,hw,hr⟩ : 0 < u ∧ 0 < v ∧ x*y = u*v ∧
      Coat.rank u+Coat.rank v ≤ 6*J := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by assumption,by assumption,by ring,by linarith [h.2.2.2,h.2.1]⟩
  have hm : 1 ≤ 2*J^2*(u*v) := by
    rw [←hw]
    have hz := mul_le_mul_of_nonneg_left hh hj.le
    nlinarith [h.low,mul_le_mul_of_nonneg_left hz (mul_pos hj hx).le]
  have hs : 6*l*J * (Coat.rank u-Coat.rank v) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*J^2*(u*v) by positivity)
    rw [one_mul]
    apply le_trans _ hm
    rwa [show 6*l*J*(Coat.rank u-Coat.rank v)*(2*J^2*(u*v)) =
      12*l*J^3*((Coat.rank u-Coat.rank v)*(u*v)) by ring, rank_sub pu pv]
  rw [sq_sub_sq]
  rcases le_total (Coat.rank u) (Coat.rank v) with hn|hn
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hl.le (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [rank_gt pu,rank_gt pv]) (sub_nonpos.mpr hn))) zero_le_one
  linarith only [hs,mul_le_mul_of_nonneg_left hr (mul_nonneg hl.le (sub_nonneg.mpr hn))]
end InBand

end Rays

end RobustWave
