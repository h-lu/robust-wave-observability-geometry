module

public import Solution.Chord

/-! From the affine chord estimate to compatibility of the real bearings of all endpoints in a common cap. -/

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

def proj (B : Vec 2 ≃L[ℝ] ℂ) (t : ℝ) : Vec 2 →L[ℝ] ℝ :=
  Complex.reCLM.comp (turn (-t) • B.toContinuousLinearMap)

theorem proj_apply (B : Vec 2 ≃L[ℝ] ℂ) (t : ℝ) (x : Vec 2) :
    proj B t x = (turn (-t) * B x).re := rfl

theorem proj_cont (B : Vec 2 ≃L[ℝ] ℂ) (x : Vec 2) : Continuous (fun t ↦ proj B t x) := by
  simp only [proj_apply,turn]
  fun_prop

theorem proj_le (B : Vec 2 ≃L[ℝ] ℂ) (t : ℝ) (x : Vec 2) : proj B t x ≤ ‖B x‖ := by
  rw [proj_apply]
  simpa using Complex.re_le_norm (turn (-t) * B x)

def loss (H b : ℝ) (z : ℝ × Vec 2) := H * depthFactor b z.1 * (1-‖z.2‖)

theorem loss_nonneg (hH : 0 < H) (h : ‖z.2‖ ≤ 1) : 0 ≤ loss H b z := by
  have := sub_nonneg.mpr h
  unfold loss depthFactor
  positivity

theorem Contact.short_difference (D : Contact W b F) (hw : W ⊆ disk.D)
    (hH : 0 < H) (hB : ∀ u ∈ W, ∀ v ∈ W, ‖B (u-v)‖ ≤ H)
    (hz : z ∈ F) (ht : |z.1| ≤ b-2)
    (hu : loss H b z < proj B t (u-z.2)) (hv : loss H b z < proj B t (v-z.2)) :
    |R.θ z.2 - T.θ z.2| < π := by
  have hn := notMem_subset (union_subset R.sub T.sub) (D.inside hz).2.2
  have he := loss_nonneg (b := b) hH (D.norm_le hz)
  apply R.diff_lt T hn _ (c := turn (-t)) (he.trans_lt hu) (he.trans_lt hv)
  by_contra! hn'
  let s := min (proj B t (u-z.2)) (proj B t (v-z.2))
  have h₁ : s ≤ proj B t (u-z.2) := min_le_left _ _
  have h₂ : s ≤ proj B t (v-z.2) := min_le_right _ _
  rw [map_sub] at h₁ h₂
  let L := -(proj B t)
  let q := s + proj B t z.2
  have heq (y) : q + L y = s + proj B t z.2 - proj B t y := rfl
  have hl (y) (hy : y ∈ frontier (R.region T)) (h : y ∉ W) : q + L y ≤ 0 :=
    R.frontier_affine T hy h L q (by rw [heq]; linarith) (by rw [heq]; linarith)
  have hm (y) (hy : y ∈ R.region T) : q + L y ≤ H := by
    apply R.max_affine T hy L q
    intro w hw'
    have hb := (proj_le B t (u-w)).trans (hB u (R.sub R.stop) w hw')
    rw [map_sub] at hb
    rw [heq]
    linarith
  have h₃ : q + L z.2 ≤ loss H b z :=
    D.exp_depth (R.open_region T) (fun _ ↦ R.inside T hw) hH L q hl hm hz ht ⟨hn,hn'⟩
  rw [heq] at h₃
  exact (lt_min hu hv).not_ge (by unfold s at h₃; linarith)

def Route.bearing (x : Vec 2) := (B (p-x)).arg + R.θ x

theorem Route.bearing_angle (hx : x ∉ W) :
    (R.bearing x : Angle) = ((B (u-x)).arg : Angle) := by
  unfold bearing
  rw [Angle.coe_add,R.lift x (notMem_subset R.sub hx)]
  abel

theorem Route.lift_near (hx : x ∉ W) (hu : 0 < proj B t (u-x))
    (he : |R.bearing x - t| ≤ π/2) :
    R.bearing x - t = (turn (-t) * B (u-x)).arg := by
  apply coe_injective_near
  · rw [Angle.coe_sub,R.bearing_angle hx,Complex.arg_mul_coe_angle (turn_ne _)
      (image_ne_of_avoid B (R.sub R.stop) hx),arg_turn,Angle.coe_neg]
    abel
  · have he' := abs_le.mp he
    have ht := abs_lt.mp (small_of_pos_re (m := turn (-t) * B (u-x)) hu)
    exact abs_lt.mpr (by constructor <;> linarith [Real.pi_pos])

theorem Route.agree (hx : x ∉ W) (hu : 0 < proj B t (u-x)) (hv : 0 < proj B t (v-x))
    (hs : |R.θ x - T.θ x| < π) (he : |R.bearing x - t| < π/2) :
    |T.bearing x - t| < π/2 := by
  have e := R.lift_near hx hu he.le
  have h := common_halfplane (c := turn (-t)) (m := B (u-x)) (n := B (v-x)) hu hv
    (R.variation T (notMem_subset (union_subset R.sub T.sub) hx)) hs.le
  have he' : T.bearing x - t = (turn (-t) * B (v-x)).arg := by
    unfold Route.bearing at e ⊢
    linarith
  rw [he']
  exact small_of_pos_re hv


end DiskUpper

end RobustWave
