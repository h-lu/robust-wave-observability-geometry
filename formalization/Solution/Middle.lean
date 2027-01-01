module

public import Solution.Star
public import Solution.ConvexWall

/-! The exact middle-point bound (paper label eq:moment), and the singleton at the threshold. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric

/-- Middle points of stationary witnesses, as defined just after Lemma 12.1. -/
def witnessMiddle {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] (B : Body d X) (b : ℝ) (K : Set X) :=
  {x | ∃ F, Witness B b (J b ×ˢ K) (J b ×ˢ (K ∩ frontier B.D)) F ∧ ((0:ℝ),x) ∈ F}

variable {d : ℕ} {Ω K : Set (Vec d)} {p x : Vec d} {b R : ℝ}

/-- A positive maximum of the strictly light-convex quadratic is attained
on a time face. The closed set need not meet the middle. -/
theorem quad_max_face {F : Set (ℝ × Vec d)} {q : ℝ}
    (hF : IsCompact F) (hs : F ⊆ J b ×ˢ K) (hp : K ⊆ closedBall p R)
    (htest : ∀ z ∈ F, z.1 ∈ Ioo (-b) b → ∀ f : ℝ × Vec d → ℝ,
      ContDiff ℝ ∞ f → IsLocalMaxOn f F z → fderiv ℝ f z ≠ 0 → TangentTest (flat Ω) f z)
    (hq : 0 ≤ q) (hq' : q < 1) {y : ℝ × Vec d} (hy : y ∈ F) :
    dist y.2 p ^ 2 - q*y.1^2 ≤ max 0 (R^2-q*b^2) := by
  let f := quadWeight p 1 q 0
  have hf : ContDiff ℝ ∞ f := quadWeight_smooth _ _ _ _
  obtain ⟨z,hz,hmax⟩ := hF.exists_isMaxOn ⟨_,hy⟩ hf.continuous.continuousOn
  have hm : dist y.2 p ^ 2 - q*y.1^2 ≤ f z := by
    simpa [f,quadWeight,dist_eq_norm] using hmax hy
  apply hm.trans
  by_contra! h
  have ht := (hs hz).1
  have hk := (hs hz).2
  have hface (he : z.1 = -b ∨ z.1 = b) : False := by
    have hz2 := pow_le_pow_left₀ (dist_nonneg (x := z.2) (y := p))
      (mem_closedBall.mp (hp hk)) 2
    rw [dist_eq_norm] at hz2
    have h1 : z.1^2 = b^2 := by rcases he with he|he <;> simp [he]
    simp only [f,quadWeight,h1] at h
    linarith [(max_lt_iff.mp h).2]
  have hnt : z.1 ∈ Ioo (-b) b :=
    ⟨ht.1.lt_of_ne fun h' ↦ hface (.inl h'.symm),ht.2.lt_of_ne fun h' ↦ hface (.inr h')⟩
  have hd : fderiv ℝ f z ≠ 0 := by
    intro he
    have h1 := quadWeight_deriv p 1 q 0 z (0,z.2 - p)
    change fderiv ℝ f z _ = _ at h1
    simp [he] at h1
    have hn := (max_lt_iff.mp h).1
    simp [f,quadWeight,h1] at hn
    nlinarith [mul_nonneg hq (sq_nonneg z.1)]
  obtain ⟨w,hw',_,hn'⟩ := tangentTest_flat.mp (htest z hz hnt f hf hmax.isLocalMaxOn hd)
  exact (quadWeight_light p 0 hq' z w hw').not_ge hn'

/-- A quadratic with positive maximum at interior time is itself
noncritical there. This directly tests an individual middle point. -/
theorem middle_bound_off_center (hK : IsCompact K) (hi : K ⊆ interior (closure Ω))
    (hb : 0 < b) (hp : K ⊆ closedBall p R)
    (hx : x ∈ witnessMiddle (flat Ω) b K) (hn : x ≠ p) :
    b^2 + dist x p ^ 2 ≤ R^2 := by
  obtain ⟨F,hw,hx⟩ := hx
  by_contra! h
  have hq : (R^2 - dist x p ^ 2) / b^2 < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨q,hq1,hq2⟩ := exists_between (max_lt zero_lt_one hq)
  have hq0 := (le_max_left _ _).trans_lt hq1
  have hq' := (div_lt_iff₀ (sq_pos_of_pos hb)).mp ((le_max_right _ _).trans_lt hq1)
  have hF := (isCompact_Icc.prod hK).of_isClosed_subset hw.closed hw.hidden
  have hm := quad_max_face (Ω := Ω) hF hw.hidden hp (fun z hz ht f hf hm hd ↦
    hw.test z hz ht f (hf.contDiffAt.of_le (by simp)) hm hd
      (fun h' ↦ False.elim (h'.2.2.2 (hi (hw.hidden hz).2)))) hq0.le hq2 hx
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at hm
  exact (le_max_iff.mp hm).elim (not_le_of_gt (sq_pos_of_pos (dist_pos.mpr hn)))
    (by intro h'; linarith)

theorem middle_bound [Nontrivial (Vec d)] (hK : IsCompact K) (hi : K ⊆ interior (closure Ω))
    (hb : 0 < b) (hp : K ⊆ closedBall p R)
    (hx : x ∈ witnessMiddle (flat Ω) b K) :
    b^2 + dist x p ^ 2 ≤ R^2 := by
  by_cases hn : x ≠ p
  · exact middle_bound_off_center hK hi hb hp hx hn
  have hxp := not_ne_iff.mp hn
  subst x
  have hf : Continuous (fun y ↦ b^2 + dist p y ^ 2) := by fun_prop
  have hg : Continuous (fun y ↦ (R + dist p y)^2) := by fun_prop
  have ht : ∀ᶠ y in 𝓝[≠] p, b^2 + dist p y ^ 2 ≤ (R+dist p y)^2 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine middle_bound_off_center hK hi hb ?_ hx (Ne.symm hy)
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z p y).trans
      (add_le_add (mem_closedBall.mp (hp hz)) le_rfl))
  simpa using le_of_tendsto_of_tendsto (hf.continuousWithinAt (x := p)).tendsto
    (hg.continuousWithinAt (x := p)).tendsto ht

theorem center_witness (Ω : Set (Vec d)) (hK : IsCompact K) (hne : K.Nonempty)
    (hcv : Convex ℝ K) (hp : K ⊆ closedBall p (radius K))
    (hb : 0 < b) (hr : b ≤ radius K) :
    p ∈ witnessMiddle (flat Ω) b K := by
  obtain ⟨v,hv,_⟩ := contact_direction hK hne hp (hb.trans_le hr) 0
  exact ⟨_,lightStar_witness hK hne hcv hp hb hr _,
    by simpa using lightStar_mem hv (show (0:ℝ) ∈ J b from ⟨neg_nonpos.mpr hb.le,hb.le⟩)⟩

/-- At equality the center is present and is the only possible middle point. -/
theorem middle_singleton (ho : IsOpen Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hne : K.Nonempty) (hcv : Convex ℝ K) (hp : K ⊆ closedBall p (radius K))
    (hr : 0 < radius K) :
    witnessMiddle (flat Ω) (radius K) K = {p} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr (center_witness Ω hK hne hcv hp hr le_rfl))
  intro x hx
  by_contra hn
  have he := middle_bound_off_center hK (hk.trans (interior_maximal subset_closure ho))
    hr hp hx (show x ≠ p from hn)
  linarith [sq_pos_of_pos (dist_pos.mpr (show x ≠ p from hn))]

theorem volume_middle_zero (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hne : K.Nonempty) (hb : 0 < b) (hr : fullTime (radius K) ≤ fullTime b) :
    (flat Ω).vol (witnessMiddle (flat Ω) b K) = 0 := by
  obtain ⟨p,hp⟩ := radius_attained hK.isBounded hne
  have hle : radius K ≤ b := by unfold fullTime at hr;linarith
  have ht := pow_le_pow_left₀ (radius_nonneg hne) hle 2
  have hs : witnessMiddle (flat Ω) b K ⊆ {p} := by
    intro x hx
    by_contra hn
    have he := middle_bound_off_center hK (hk.trans (interior_maximal subset_closure hΩ.2.1))
      hb hp hx (show x ≠ p from hn)
    linarith [sq_pos_of_pos (dist_pos.mpr (show x ≠ p from hn))]
  have hdim : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hΩ.1
  have : Nontrivial (Vec d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rwa [finrank_euclideanSpace_fin])
  exact measure_mono_null hs (show (volume.restrict Ω) {p} = 0 from measure_singleton _)

theorem no_exterior_witness_above (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hne : K.Nonempty) (hb : radius K < b) :
    witnessMiddle (flat Ω) b K = ∅ := by
  obtain ⟨p,hp⟩ := radius_attained hK.isBounded hne
  have hdim : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hΩ.1
  have : Nontrivial (Vec d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rwa [finrank_euclideanSpace_fin])
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := middle_bound hK (hk.trans (interior_maximal subset_closure hΩ.2.1))
    ((radius_nonneg hne).trans_lt hb) hp hx
  exact (pow_lt_pow_left₀ hb (radius_nonneg hne) (by decide : 2 ≠ 0)).not_ge
    ((le_add_of_nonneg_right (sq_nonneg _)).trans he)

end RobustWave
