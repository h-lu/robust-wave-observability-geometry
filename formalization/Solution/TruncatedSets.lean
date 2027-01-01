module

public import Solution.SecondContact

/-! Localization by translation and truncation preserves the two sets and the relative test in the smaller ball. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}


def piece (S : Set E) (x : E) (r : ℝ) := closedBall (0:E) r ∩ (fun h ↦ x+h) ⁻¹' S

omit [NormedSpace ℝ E] in
theorem piece_zero (hx : x ∈ S) (hr : 0 < r) : (0:E) ∈ piece S x r :=
  ⟨mem_closedBall_self hr.le,by simpa⟩

theorem piece_compact [FiniteDimensional ℝ E] (hs : IsClosed S) (x : E) (r : ℝ) :
    IsCompact (piece S x r) :=
  (isCompact_closedBall 0 r).inter_right (hs.preimage (by fun_prop))

theorem lower_back {v : E} (hv : ‖v‖ < r) (hl : Lower (piece S x r) v p L) :
    Lower S (x+v) p L := by
  have ht : Tendsto (fun y ↦ y-x) (𝓝[S] (x+v)) (𝓝 v) := by
    simpa using ((continuous_id.sub continuous_const).tendsto (x+v)
      (f:=fun y : E ↦ y-x)).mono_left (nhdsWithin_le_nhds (s:=S))
  have hn : Tendsto (fun y ↦ y-x) (𝓝[S] (x+v)) (𝓝[piece S x r] v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin,ht.eventually
      (isOpen_ball.mem_nhds (show v ∈ ball 0 r from by simpa))] with y hy hh
    exact ⟨ball_subset_closedBall hh,by simpa⟩
  filter_upwards [hn.eventually hl] with y hy
  rwa [← sub_sub]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set F} {z : E × F} {D : Bi (E × F)} {δ : ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem prod_piece : piece S z.1 r ×ˢ piece T z.2 r = piece (S ×ˢ T) z r := by
  ext ⟨x,y⟩
  simp only [piece,mem_prod,mem_inter_iff,mem_preimage,mem_closedBall,dist_zero_right,
    Prod.norm_def,max_le_iff,Prod.fst_add,Prod.snd_add]
  tauto

theorem local_model [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hs : IsClosed S) (ht : IsClosed T) (hz : z ∈ S ×ˢ T)
    {Φ : E × F → ℝ} (hf : ContDiffAt ℝ 2 Φ z) (hm : IsLocalMinOn Φ (S ×ˢ T) z)
    (hc : ∀ v, ‖v‖^2 ≤ D v v) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ Model (piece S z.1 r ×ˢ piece T z.2 r) (fderiv ℝ Φ z)
      ((1/2 : ℝ) • fderiv ℝ (fderiv ℝ Φ) z + δ • D) D δ := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhdsWithin_iff.mp (local_bound hf hm hc hd)
  refine ⟨r/2,half_pos hr,?_⟩
  rw [prod_piece]
  refine ⟨piece_compact (hs.prod ht) _ _,piece_zero hz (half_pos hr),hd,?_,hc⟩
  intro v hv
  have h : z+v ∈ ball z r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    have hv' := mem_closedBall.mp hv.1
    rw [dist_zero_right] at hv'
    linarith
  have hu := hh (show z+v ∈ ball z r ∩ (S ×ˢ T) from ⟨h,hv.2⟩)
  simp only [mem_ofPred_eq,add_sub_cancel_left,add_apply,smul_apply,smul_eq_mul] at hu ⊢
  linarith

end Sums

end RobustWave
