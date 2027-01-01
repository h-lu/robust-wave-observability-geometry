module

public import Solution.Statement
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-! The enclosing radius and the balancing property of extremal contacts, §12. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
variable {d : ℕ} {K : Set (Vec d)}

private theorem radius_bddBelow (hne : K.Nonempty) :
    BddBelow {r : ℝ | ∃ p, K ⊆ closedBall p r} := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨0, ?_⟩
  rintro r ⟨p, hp⟩
  exact dist_nonneg.trans (mem_closedBall.mp (hp hx))

theorem radius_le (hne : K.Nonempty) {p : Vec d} {r : ℝ} (hp : K ⊆ closedBall p r) :
    radius K ≤ r := csInf_le (radius_bddBelow hne) ⟨p, hp⟩

theorem radius_nonneg (hne : K.Nonempty) : 0 ≤ radius K := by
  obtain ⟨x, hx⟩ := hne
  apply Real.sInf_nonneg
  rintro r ⟨p, hp⟩
  exact dist_nonneg.trans (mem_closedBall.mp (hp hx))

/-- Attainment uses compactness of a bounded set of centers and radii.
No regularity of the compact set is necessary. -/
theorem radius_attained (hK : Bornology.IsBounded K) (hne : K.Nonempty) :
    ∃ p, K ⊆ closedBall p (radius K) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨M, hM⟩ := hK.subset_closedBall x
  have hM0 : 0 ≤ M := dist_nonneg.trans (mem_closedBall.mp (hM hx))
  let S : Set (Vec d × ℝ) := (closedBall x M ×ˢ Icc 0 M) ∩
    ⋂ a ∈ K, {z | dist a z.1 ≤ z.2}
  have hc : IsCompact S := by
    refine ((isCompact_closedBall x M).prod isCompact_Icc).inter_right
      (isClosed_biInter fun a _ ↦ isClosed_le ?_ continuous_snd)
    exact continuous_const.dist continuous_fst
  have hs : (x,M) ∈ S :=
    ⟨⟨mem_closedBall_self hM0, hM0, le_rfl⟩,
      mem_iInter₂.mpr fun a ha ↦ mem_closedBall.mp (hM ha)⟩
  obtain ⟨⟨p,r⟩, hp, hr⟩ := hc.exists_isMinOn ⟨_, hs⟩ continuous_snd.continuousOn
  have hle : r ≤ radius K := by
    refine le_csInf ⟨M,x,hM⟩ ?_
    rintro s ⟨q, hq⟩
    rcases le_total M s with h | h
    · exact hp.1.2.2.trans h
    have hxq := mem_closedBall.mp (hq hx)
    exact hr (show (q,s) ∈ S from
      ⟨⟨mem_closedBall.mpr ((dist_comm q x).le.trans (hxq.trans h)),
        dist_nonneg.trans hxq, h⟩,
        mem_iInter₂.mpr fun a ha ↦ mem_closedBall.mp (hq ha)⟩)
  exact ⟨p, fun a ha ↦ mem_closedBall.mpr
    (le_trans (show dist a p ≤ r from mem_iInter₂.mp hp.2 a ha) hle)⟩

theorem diam_le_twice_radius (hK : Bornology.IsBounded K) (hne : K.Nonempty) :
    diam K ≤ 2 * radius K := by
  obtain ⟨_, hp⟩ := radius_attained hK hne
  exact diam_le_of_subset_closedBall (radius_nonneg hne) hp

/-- The balancing property in the dual form needed at the vertex of (12.2).
For any real linear functional one of the farthest points lies on the
nonnegative side of its level plane through the center. -/
theorem radius_contact (hK : IsCompact K) (hne : K.Nonempty)
    {p : Vec d} (hp : K ⊆ closedBall p (radius K)) (l : Vec d →L[ℝ] ℝ) :
    ∃ x ∈ K, dist x p = radius K ∧ 0 ≤ l (x - p) := by
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ (Vec d)).surjective l
  by_contra! h
  let P : ℝ → Vec d → Prop := fun t x ↦
    dist x (p - t • w) < radius K ∨ 2 * ⟪w,x-p⟫ + t * ‖w‖ ^ 2 < 0
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, P t x := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    rcases lt_or_eq_of_le (mem_closedBall.mp (hp hy)) with hd | hd
    · have hn : Continuous (fun z : ℝ × Vec d ↦ dist z.2 (p - z.1 • w)) := by fun_prop
      exact ((hn.continuousAt (x := (0, y))).eventually
        (gt_mem_nhds (show dist y (p - (0 : ℝ) • w) < radius K by simpa using hd))).mono
          fun _ hh ↦ Or.inl hh
    · have hn : Continuous (fun z : ℝ × Vec d ↦ 2 * ⟪w,z.2-p⟫ + z.1 * ‖w‖ ^ 2) := by fun_prop
      have hw : ⟪w, y-p⟫ < 0 := h y hy hd
      exact ((hn.continuousAt (x := (0, y))).eventually
        (gt_mem_nhds (show 2 * ⟪w,y-p⟫ + (0 : ℝ) * ‖w‖ ^ 2 < 0 by linarith))).mono
          fun _ hh ↦ Or.inr hh
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htu⟩ := (hpos.and (hu.filter_mono nhdsWithin_le_nhds)).exists
  let q := p - t • w
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne
    (show ContinuousOn (fun z ↦ dist z q) K from
      (continuous_id.dist continuous_const).continuousOn)
  have hxq : radius K ≤ dist x q := radius_le (p := q) hne
    (fun _ ha ↦ mem_closedBall.mpr (hmax ha))
  rcases htu x hx with hlt | hlt
  · exact (not_lt_of_ge hxq) hlt
  have hh : ‖x - p‖ ≤ ‖x - (p - t • w)‖ := by
    simpa only [dist_eq_norm, q] using (mem_closedBall.mp (hp hx)).trans hxq
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [show x - (p - t • w) = x - p + t • w by abel, norm_add_sq_real, real_inner_smul_right, real_inner_comm w (x-p),
    norm_smul, Real.norm_of_nonneg ht.le] at hs
  nlinarith [mul_neg_of_pos_of_neg ht hlt]

theorem radius_center_mem (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    {p : Vec d} (hp : K ⊆ closedBall p (radius K)) : p ∈ K := by
  by_contra h
  obtain ⟨l, u, h1, h2⟩ := geometric_hahn_banach_closed_point hconv hK.isClosed h
  obtain ⟨x, hx, _, hx'⟩ := radius_contact hK hne hp l
  rw [map_sub] at hx'
  linarith [h1 x hx]

/-- Unit directions of contacts with the minimizing sphere. -/
def contacts (K : Set (Vec d)) (p : Vec d) :=
  {v : Vec d | ‖v‖ = 1 ∧ p + radius K • v ∈ K}

theorem contacts_compact (hK : IsCompact K) (p : Vec d) : IsCompact (contacts K p) := by
  have h : contacts K p = sphere 0 1 ∩ (fun v ↦ p + radius K • v) ⁻¹' K := by
    ext v
    simp [contacts]
  rw [h]
  exact (isCompact_sphere _ _).inter_right (hK.isClosed.preimage (by fun_prop))

theorem contact_direction (hK : IsCompact K) (hne : K.Nonempty)
    {p : Vec d} (hp : K ⊆ closedBall p (radius K)) (hr : 0 < radius K)
    (l : Vec d →L[ℝ] ℝ) : ∃ v ∈ contacts K p, 0 ≤ l v := by
  obtain ⟨x,hx,hd,hl⟩ := radius_contact hK hne hp l
  refine ⟨(radius K)⁻¹ • (x-p),⟨?_,?_⟩,?_⟩
  · rw [norm_smul,← dist_eq_norm,hd,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_cancel₀ hr.ne']
  · rwa [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  · rw [map_smul,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hr.le) hl

theorem contact_segment (hcv : Convex ℝ K) {p v : Vec d} (hp : p ∈ K)
    (hv : v ∈ contacts K p) (hr : 0 < radius K) {r : ℝ} (hs : r ∈ Icc 0 (radius K)) :
    p + r • v ∈ K := by
  have he : r / radius K ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 hr.le,(div_le_one hr).mpr hs.2⟩
  have h := hcv.lineMap_mem hp hv.2 he
  rwa [AffineMap.lineMap_apply_module',add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne',
    add_comm] at h

end RobustWave
