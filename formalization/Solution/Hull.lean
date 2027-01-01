module

public import Solution.Sheet

/-! The supporting half-plane of Lemma hull. A clopen argument in the space of directions replaces simultaneous choices of finitely many representatives. -/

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

theorem turn_cancel (t : ℝ) : turn (-t) * turn t = 1 := by
  rw [turn,turn,Complex.ofReal_neg,neg_mul,Complex.exp_neg,inv_mul_cancel₀ (Complex.exp_ne_zero _)]

theorem turn_period (t : ℝ) : turn (t+2*π) = turn t := by
  simp only [turn,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,add_mul,
    Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem proj_arg (B : Vec 2 ≃L[ℝ] ℂ) (x : Vec 2) : proj B (B x).arg x = ‖B x‖ := by
  have h : (‖B x‖ : ℂ) * turn (B x).arg = B x := Complex.norm_mul_exp_arg_mul_I _
  have e : turn (-(B x).arg) * B x = (‖B x‖ : ℂ) := by
    calc
      _ = turn (-(B x).arg) * ((‖B x‖:ℂ) * turn (B x).arg) := by rw [h]
      _ = _ := by rw [mul_left_comm,turn_cancel,mul_one]
  rw [proj_apply,e,Complex.ofReal_re]

def sheet (W : Set (Vec 2)) (B : Vec 2 ≃L[ℝ] ℂ) (p x : Vec 2) (r : ℝ) : Set ℝ :=
  {t | ∃ u, ∃ R : Route W B p u, r < proj B t (u-x) ∧ |R.bearing x - t| < π/2}

theorem sheet_open : IsOpen (sheet W B p x r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨u,R,hg,he⟩
  filter_upwards [continuousAt_const.eventually_lt (proj_cont B (u-x)).continuousAt hg,
    (continuousAt_const.sub continuousAt_id).abs.eventually_lt continuousAt_const he]
    with s hs hs'
  exact ⟨u,R,hs,hs'⟩

theorem cap_gap (hw : RelOpen disk.D W) (hc : IsPreconnected W) (hx : x ∉ W)
    (hr : 0 ≤ r) (B : Vec 2 ≃L[ℝ] ℂ)
    (hshort : ∀ p u v, ∀ R : Route W B p u, ∀ T : Route W B p v, ∀ t,
      r < proj B t (u-x) → r < proj B t (v-x) → |R.θ x - T.θ x| < π) :
    ∃ t, ∀ u ∈ W, proj B t (u-x) ≤ r := by
  by_contra! hall
  obtain ⟨p,hp,he⟩ := hall 0
  let R := Route.base B hp
  let α := (B (p-x)).arg
  have hg : r < proj B α (p-x) := by
    unfold α
    rw [proj_arg]
    exact he.trans_le (proj_le _ _ _)
  have h₀ : α ∈ sheet W B p x r :=
    ⟨p,R,hg,by change |α + 0 - α| < π/2; simp [Real.pi_pos]⟩
  have heq (t : ℝ) (u : Vec 2) (T : Route W B p u) (hu : r < proj B t (u-x))
      (ht : t ∈ sheet W B p x r) : |T.bearing x - t| < π/2 := by
    obtain ⟨v,V,hv,hv'⟩ := ht
    exact V.agree T hx (hr.trans_lt hv) (hr.trans_lt hu) (hshort p v u V T t hv hu) hv'
  have hcl : IsClosed (sheet W B p x r) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨u,hu,hgt⟩ := hall t
    obtain ⟨T⟩ := has_route B hw hc hp hu
    have hfar : π/2 < |T.bearing x - t| := by
      by_contra! h
      apply ht
      refine ⟨u,T,hgt,?_⟩
      rw [T.lift_near hx (hr.trans_lt hgt) h]
      exact small_of_pos_re (hr.trans_lt hgt)
    filter_upwards [continuousAt_const.eventually_lt (proj_cont B (u-x)).continuousAt hgt,
      continuousAt_const.eventually_lt (continuousAt_const.sub continuousAt_id).abs hfar]
      with s hs hs' h
    exact (heq s u T hs h).not_ge hs'.le
  have ht : α+2*π ∈ sheet W B p x r := by
    rw [IsClopen.eq_univ ⟨hcl,sheet_open⟩ ⟨α,h₀⟩]
    exact mem_univ _
  have hper : r < proj B (α+2*π) (p-x) := by
    rw [proj_apply,show -(α+2*π) = -α - 2*π by ring,
      show turn (-α-2*π) = turn (-α) by
        simpa using (turn_period (-α-2*π)).symm]
    exact hg
  have h := heq _ _ R hper ht
  change |α + 0 - (α + 2*π)| < π/2 at h
  linarith [(abs_lt.mp h).1,Real.pi_pos]

theorem Contact.hull (D : Contact W b F) (hw : RelOpen disk.D W) (hc : IsPreconnected W)
    (hH : 0 < H) (hB : ∀ u ∈ W, ∀ v ∈ W, ‖B (u-v)‖ ≤ H)
    (hz : z ∈ F) (ht : |z.1| ≤ b-2) :
    ∃ t, ∀ u ∈ closure (convexHull ℝ W), proj B t (u-z.2) ≤ loss H b z := by
  obtain ⟨t,he⟩ := cap_gap hw hc (D.inside hz).2.2 (loss_nonneg hH (D.norm_le hz)) B
    (fun _ _ _ R T _ ↦ D.short_difference R T hw.subset hH hB hz ht)
  let r := loss H b z + proj B t z.2
  have hs : W ⊆ {u | proj B t u ≤ r} := by
    intro u hu
    exact sub_le_iff_le_add.mp ((map_sub (proj B t) u z.2) ▸ he u hu)
  have hf := closure_minimal (convexHull_min hs (convex_halfSpace_le (proj B t).isLinear r))
    (isClosed_le (proj B t).continuous continuous_const)
  refine ⟨t,fun u hu ↦ ?_⟩
  rw [map_sub,sub_le_iff_le_add]
  exact hf hu


end DiskUpper

end RobustWave
