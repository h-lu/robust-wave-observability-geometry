module

public import Solution.Exterior
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Interior localization and persistence of the exterior obstruction, Section 12.3. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open AffineMap Metric
variable {d : ℕ} {Ω K : Set (Vec d)} {b : ℝ}

/-- Radius scales exactly. This proof pulls the minimizing ball back,
so it works even for a compact set with no interior. -/
theorem radius_homothety (hK : IsCompact K) (hne : K.Nonempty) (a : Vec d)
    {t : ℝ} (ht : 0 < t) : radius (homothety a t '' K) = t * radius K := by
  let A := homothety a t '' K
  have ha : IsCompact A := hK.image (homothety a t).continuous_of_finiteDimensional
  have he : A.Nonempty := hne.image _
  apply le_antisymm
  · obtain ⟨p,hp⟩ := radius_attained hK.isBounded hne
    apply radius_le he (p := homothety a t p)
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall, dist_homothety, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hp hx)) ht.le
  · obtain ⟨p,hp⟩ := radius_attained ha.isBounded he
    rw [mul_comm, ← le_div_iff₀ ht]
    apply radius_le hne (p := homothety a t⁻¹ p)
    intro x hx
    have hh := mem_closedBall.mp (hp (mem_image_of_mem _ hx))
    rw [mem_closedBall, le_div_iff₀ ht, mul_comm, ← Real.norm_of_nonneg ht.le,
      ← dist_homothety, ← homothety_mul_apply, Real.norm_of_nonneg ht.le, mul_inv_cancel₀ ht.ne']
    simpa using hh

theorem interior_large_radius (hK : IsCompact K) (hcv : Convex ℝ K)
    (hi : (interior K).Nonempty) (hb : 0 < b) (hlt : b < radius K) :
    ∃ A ⊆ interior K, IsCompact A ∧ A.Nonempty ∧ Convex ℝ A ∧ b < radius A := by
  obtain ⟨a,ha⟩ := hi
  have hR := hb.trans hlt
  obtain ⟨t, ht, ht'⟩ := exists_between ((div_lt_one hR).mpr hlt)
  have ht0 := (div_pos hb hR).trans ht
  have he : K.Nonempty := ⟨a, interior_subset ha⟩
  refine ⟨homothety a t '' K, ?_, hK.image (homothety a t).continuous_of_finiteDimensional,
    he.image _, hcv.affine_image _, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply hcv.openSegment_interior_self_subset_interior ha hx
    rw [openSegment_eq_image_lineMap, homothety_eq_lineMap]
    exact mem_image_of_mem _ ⟨ht0,ht'⟩
  · rw [radius_homothety hK he _ ht0]
    exact (div_lt_iff₀ hR).mp ht

/-- The strictly subcritical obstruction is compactly contained in the
interior and persists on a strictly longer time interval. -/
theorem interior_obstruction (ho : IsOpen Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hcv : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b)
    (hlt : fullTime b < fullTime (radius K)) :
    ∃ A ⊆ interior K, IsCompact A ∧ ∃ σ : ℝ, 0 < σ ∧
      ¬Static (flat Ω) (b + σ) (closure Ω \ A) := by
  have hbr : b < radius K := by unfold fullTime at hlt; linarith
  obtain ⟨A,ha,hac,he,hv,hl⟩ := interior_large_radius hK hcv hi hb hbr
  refine ⟨A,ha,hac,radius A - b, sub_pos.mpr hl, ?_⟩
  rw [add_sub_cancel, static_exterior_iff ho hac
    (ha.trans (interior_subset.trans hk)) he hv (hb.trans hl)]
  exact lt_irrefl _

theorem exterior_margin_obstruction {W₀ : Set (Vec d)} (hK : IsCompact K)
    (hk : K ⊆ Ω) (hne : K.Nonempty) (hcv : Convex ℝ K) (hb : 0 < b)
    (hle : fullTime b ≤ fullTime (radius K))
    (hw : Margin (closure Ω) (closure Ω \ K) W₀) :
    ¬ Static (flat Ω) b (closure W₀) := by
  intro hc
  have hi : K ⊆ closure Ω := hk.trans subset_closure
  have hlt : radius K < b := by
    apply Certificate.radius_lt hc hb hK hne hcv hi
    exact fun _ hz ↦ ⟨hz.1, hi hz.2, fun hn ↦ (hw.2.2 hn).2 hz.2⟩
  unfold fullTime at hle
  linarith

end RobustWave
