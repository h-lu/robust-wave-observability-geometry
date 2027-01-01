module

public import Solution.Route

/-! The open winding region for two routes and the closing chord. A maximum estimate for every affine separator. -/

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
open Real (Angle)
variable {u p y : Vec 2} {B : Vec 2 ≃L[ℝ] ℂ} {r s : ℝ} {c m n : ℂ}
variable (R : Route W B p u) (T : Route W B p v)

def Route.region : Set (Vec 2) := {x | x ∉ R.K ∪ T.K ∧ π < |R.θ x - T.θ x|}

theorem Route.open_region : IsOpen (R.region T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨ho,he⟩
  obtain ⟨hr,ht⟩ := not_or.mp ho
  exact inter_mem ((R.compact.union T.compact).isClosed.isOpen_compl.mem_nhds ho)
    (continuousAt_const.eventually_lt ((R.cont x hr).sub (T.cont x ht)).abs he)

theorem Route.variation (h : x ∉ R.K ∪ T.K) :
    ((R.θ x - T.θ x : ℝ) : Angle) = ((B (u-x)).arg : Angle) - (B (v-x)).arg := by
  rw [Angle.coe_sub,R.lift x (not_or.mp h).1,T.lift x (not_or.mp h).2,sub_sub_sub_cancel_right]

theorem Route.diff_lt (ho : x ∉ R.K ∪ T.K) (he : |R.θ x - T.θ x| ≤ π)
    (hu : 0 < (c * B (u-x)).re) (hv : 0 < (c * B (v-x)).re) :
    |R.θ x - T.θ x| < π := by
  rw [common_halfplane hu hv (R.variation T ho) he]
  have h₁ := abs_lt.mp (small_of_pos_re hu)
  have h₂ := abs_lt.mp (small_of_pos_re hv)
  exact abs_lt.mpr (by constructor <;> linarith)

theorem exists_re_mul (B : Vec 2 ≃L[ℝ] ℂ) (L : Vec 2 →L[ℝ] ℝ) :
    ∃ c : ℂ, ∀ y, (c * B y).re = L y := by
  let l := L.comp B.symm.toContinuousLinearMap
  refine ⟨(l 1:ℂ) - (l Complex.I : ℂ) * Complex.I,fun y ↦ ?_⟩
  have e : (B y).re • (1:ℂ) + (B y).im • Complex.I = B y := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im (B y)
  have he := congrArg l e
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have ee : l (B y) = L y := by simp [l]
  rw [← ee,← he]
  simp [Complex.mul_re,mul_comm]

theorem Route.nonpositive (hx : x ∈ R.region T) (L : Vec 2 →L[ℝ] ℝ)
    (hl : ∀ y ∈ R.K ∪ T.K, L (y-x) > 0) : False := by
  obtain ⟨c,hc⟩ := exists_re_mul B L
  have he (y) (hy : y ∈ R.K ∪ T.K) : 0 < (c * B (y-x)).re := (hc _).symm ▸ hl y hy
  have h := hx.2
  rw [R.branch x c (fun y hy ↦ he y (Or.inl hy)),
    T.branch x c (fun y hy ↦ he y (Or.inr hy)),sub_sub_sub_cancel_right] at h
  have h₁ := abs_lt.mp (small_of_pos_re (he u (.inl R.stop)))
  have h₂ := abs_lt.mp (small_of_pos_re (he v (.inr T.stop)))
  exact (not_lt.mpr (abs_le.mpr (by constructor <;> linarith))) h

theorem Route.inside (hw : W ⊆ disk.D) (hx : x ∈ R.region T) : ‖x‖ < 1 := by
  by_contra! hn
  apply R.nonpositive T hx (-(innerSL ℝ x))
  intro y hy
  have h := mem_disk.mp (hw (union_subset R.sub T.sub hy))
  have he : x ≠ y := fun e ↦ hx.1 (e.symm ▸ hy)
  have hh : 0 < ‖x-y‖^2 := pow_pos (norm_sub_pos_iff.mpr he) _
  rw [norm_sub_sq_real] at hh
  change 0 < -⟪x,y-x⟫
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg y]

theorem Route.max_affine (hx : x ∈ R.region T) (L : Vec 2 →L[ℝ] ℝ) (q : ℝ)
    (hl : ∀ y ∈ W, q + L y ≤ H) : q + L x ≤ H := by
  by_contra! he
  apply R.nonpositive T hx (-L)
  intro y hy
  rw [neg_apply,map_sub]
  linarith [hl y (union_subset R.sub T.sub hy)]

theorem Route.frontier_affine (hx : x ∈ frontier (R.region T)) (ho : x ∉ W)
    (L : Vec 2 →L[ℝ] ℝ) (q : ℝ) (hu : q + L u ≤ 0) (hv : q + L v ≤ 0) :
    q + L x ≤ 0 := by
  by_contra! he
  have hn := notMem_subset (union_subset R.sub T.sub) ho
  obtain ⟨c,hc⟩ := exists_re_mul B (-L)
  have hl : |R.θ x - T.θ x| ≤ π := le_of_not_gt fun e ↦ hx.2
    ((R.open_region T).interior_eq.symm ▸ (show x ∈ R.region T from ⟨hn,e⟩))
  have hd := R.diff_lt T hn hl (c := c)
    (by rw [hc,neg_apply,map_sub]; linarith)
    (by rw [hc,neg_apply,map_sub]; linarith)
  obtain ⟨hr,ht⟩ := not_or.mp hn
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually
    (((R.cont _ hr).sub (T.cont _ ht)).abs.eventually_lt continuousAt_const hd)).exists
  exact (not_lt.mpr hy.2.le) hy'


end DiskUpper

end RobustWave
