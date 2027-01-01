module

public import Solution.Vary

/-! Localization of maxima of a one-parameter variation around a strict relative maximum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Compact
variable {A : Type*} [TopologicalSpace A] [RegularSpace A] {K : Set A}
    {z : A} {L : ℝ → A → ℝ} {P : ℝ → A → Prop}

theorem strict_max_perturb (hc : IsCompact K) (hz : z ∈ K)
    (hm : ∀ᶠ x in 𝓝 z, x ∈ K → x ≠ z → L 0 x < L 0 z)
    (hp : ∀ᶠ w : ℝ × A in 𝓝 (0,z), P w.1 w.2 ∧ ContinuousAt (Function.uncurry L) w) :
    ∃ r : ℝ, 0 < r ∧ ∃ x ∈ K, P r x ∧ L 0 x ≤ L 0 z ∧ L r z ≤ L r x ∧ IsLocalMaxOn (L r) K x := by
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨D,hD,hd,hd'⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV hm)
  have hzD := mem_of_mem_nhds hD
  have hk := hc.inter_right hd
  have he : ∀ r ∈ U, ∀ x ∈ D, P r x ∧ ContinuousAt (Function.uncurry L) (r,x) :=
    fun r hr x hx ↦ @hs (r,x) ⟨hr,(hd' hx).1⟩
  have hU0 := mem_of_mem_nhds hU
  have ha : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ K ∩ D, x ∈ interior D ∨ L r x < L r z := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    by_cases h : x = z
    · subst x
      have hh := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hD)
      have hi : ∀ᶠ w : ℝ × A in 𝓝 (0,z), w.2 ∈ interior D :=
        continuous_snd.continuousAt.eventually hh
      exact hi.mono fun _ h ↦ .inl h
    have h₁ := (he 0 hU0 x hx.2).2
    have h₂ : ContinuousAt (fun w : ℝ × A ↦ L w.1 z) (0,x) :=
      (he 0 hU0 z hzD).2.comp (x := (0,x)) (g := Function.uncurry L) (f := fun w : ℝ × A ↦ (w.1,z)) (continuousAt_fst.prodMk_nhds continuousAt_const)
    have hl : L 0 x < L 0 z := (hd' hx.2).2 hx.1 h
    have hneg := (h₁.sub h₂).eventually (gt_mem_nhds (sub_neg.mpr hl))
    exact hneg.mono fun _ h ↦ .inr (sub_neg.mp h)
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hrU,hr'⟩ := (hpos.and ((Eventually.and hU ha).filter_mono nhdsWithin_le_nhds)).exists
  have hl : ContinuousOn (L r) (K ∩ D) := by
    intro x hx
    have ht : ContinuousAt (L r) x :=
      (he r hrU x hx.2).2.comp (x := x) (g := Function.uncurry L) (f := fun y ↦ (r,y)) (continuousAt_const.prodMk_nhds continuousAt_id)
    exact ht.continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn ⟨z,hz,hzD⟩ hl
  have hi := (hr' x hx).resolve_right (not_lt.mpr (hmax ⟨hz,hzD⟩))
  have h0 : L 0 x ≤ L 0 z := by
    rcases eq_or_ne x z with h | h
    · exact le_of_eq (congrArg (L 0) h)
    exact ((hd' hx.2).2 hx.1 h).le
  refine ⟨r,hr,x,hx.1,(he r hrU x hx.2).1,h0,hmax ⟨hz,hzD⟩,?_⟩
  have hh := hmax.isLocalMaxOn
  unfold IsLocalMaxOn at *
  rwa [inter_comm,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hi))] at hh
end Compact

end RobustWave
