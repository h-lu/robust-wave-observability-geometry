module

public import Solution.ExposeTest
public import Solution.StrictAvoid

/-! Measured-wall avoidance (eq:avoids), with the strict/exposed disjunction pointwise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

/-- If f≤0 and g is strictly negative on the zero set away from z, then a
nonnegative value of f+εg must be near z for small positive ε. The
neighborhood may also impose an open condition on ε. -/
theorem compact_perturb_near {A : Type*} [TopologicalSpace A] {S : Set A}
    (hc : IsCompact S) {f g : A → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ x ∈ S, f x ≤ 0) {z : A}
    (hz : ∀ x ∈ S, f x = 0 → x ≠ z → g x < 0)
    {P : ℝ → A → Prop} (hp : ∀ᶠ x : ℝ × A in 𝓝 (0,z), P x.1 x.2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ S, 0 ≤ f x + ε * g x → P ε x := by
  have hh : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ x ∈ S, f x + ε * g x < 0 ∨ g x < 0 ∨ P ε x := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    rcases (h0 x hx).lt_or_eq with hn | he
    · have hu : Continuous (fun w : ℝ × A ↦ f w.2 + w.1 * g w.2) := by fun_prop
      exact ((hu.continuousAt (x := (0,x))).eventually (gt_mem_nhds
        (show f x + 0 * g x < 0 by simpa using hn))).mono fun _ h ↦ .inl h
    by_cases h : x = z
    · subst x
      exact hp.mono fun _ h ↦ .inr (.inr h)
    have hu : Continuous (fun w : ℝ × A ↦ g w.2) := hg.comp continuous_snd
    exact ((hu.continuousAt (x := (0,x))).eventually (gt_mem_nhds (hz x hx he h))).mono
      fun _ h ↦ .inr (.inl h)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε h he
  intro x hx hn
  rcases h x hx with h' | h' | h'
  · exact False.elim (h'.not_ge hn)
  · exact False.elim ((add_neg_of_nonpos_of_neg (h0 x hx)
      (mul_neg_of_pos_of_neg he h')).not_ge hn)
  exact h'
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable [IsManifold (Iₑ d) ∞ X] {Φ : X → Vec d} {y : Vec d}

theorem Witness.avoids_exposed (hw : Witness B b H E F) (hB : Admissible B)
    (hc : IsCompact F) (hF : ∀ z ∈ F, z.2 ∈ B.D)
    (ht : t ∈ Ioo (-b) b) (hne : ∀ᶠ z in 𝓝 (t,p), z ∉ E)
    (hex : ExposedEuclidean B p) : (t,p) ∉ F := by
  intro hz
  obtain ⟨Φ,hs,_,_,hd,a,ha,hplane⟩ := hex
  have hΦ : Realizes B Φ := ⟨hs,hd⟩
  have hcont := hs.continuous
  let f := fun z : ℝ × X ↦ ⟪a,Φ z.2 - Φ p⟫
  let g := fun z : ℝ × X ↦ ‖Φ z.2 - Φ p‖ ^ 2 - (z.1-t)^2 / 2
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hn (z : ℝ × X) (h : z ∈ F) : f z ≤ 0 := by
    by_cases hh : z.2 = p
    · simp [f,hh]
    exact (hplane _ (hF z h) hh).le
  have hneg (z : ℝ × X) (h : z ∈ F) (he : f z = 0) (hne' : z ≠ (t,p)) : g z < 0 := by
    have hh : z.2 = p := by
      by_contra h'
      exact (hplane _ (hF z h) h').ne he
    have ht' : z.1 ≠ t := fun h ↦ hne' (Prod.ext h hh)
    simp only [g,hh,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht')]
  let P := fun (ε : ℝ) (z : ℝ × X) ↦
    z.1 ∈ Ioo (-b) b ∧ z ∉ E ∧ 0 < 1 + 2 * ε * ⟪Φ z.2 - Φ p,a⟫
  have hp : ∀ᶠ w : ℝ × ℝ × X in 𝓝 (0,t,p), P w.1 w.2 := by
    have hu : Continuous (fun w : ℝ × ℝ × X ↦ 1 + 2 * w.1 * ⟪Φ w.2.2 - Φ p,a⟫) := by
      fun_prop
    have htime : ∀ᶠ z : ℝ × X in 𝓝 (t,p), z.1 ∈ Ioo (-b) b :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
    filter_upwards [continuous_snd.continuousAt.eventually (htime.and hne),
      hu.continuousAt.eventually (lt_mem_nhds (a := (0:ℝ)) (by simp))] with w hw h'
    exact ⟨hw.1,hw.2,h'⟩
  have hpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h⟩ := (hpos.and
    (compact_perturb_near hc hf hg hn hneg hp)).exists
  have hε' : 0 < ε := hε
  let T := exposedTest (Φ p) a ε
  let S := T ∘ productMap t Φ
  have hSc : Continuous S :=
    (exposedTest_smooth _ _ _).continuous.comp
      ((continuous_fst.sub continuous_const).prodMk (hcont.comp continuous_snd))
  obtain ⟨z,hwz,hm⟩ := hc.exists_isMaxOn ⟨_,hz⟩ hSc.continuousOn
  have hzero : S (t,p) = 0 := by simp [S,T,exposedTest,productMap,quadWeight]
  have hval : f z + ε * g z = S z := by
    simp only [f,g,S,T,Function.comp_apply,exposedTest,productMap,quadWeight]
    ring
  obtain ⟨ht',he',hd'⟩ := h z hwz (hzero ▸ hval.symm ▸ hm hz)
  exact hw.exclude_flat_test hB hΦ hwz (hF z hwz) ht' he'
    ((exposedTest_smooth _ _ _).contDiffAt.of_le (by simp))
    (exposedTest_light _ _ hε' _) (exposedTest_noncritical ha hd') hm.isLocalMaxOn

/-- Eq. (avoids). No curvature condition is imposed off the measured wall.
Relative openness is in the open time interval, so endpoints are retained. -/
theorem Witness.avoids_measured
    (hw : Witness B b H ((H ∩ (J b ×ˢ frontier B.D)) \ G) F)
    (hB : Admissible B) (hH : H ⊆ J b ×ˢ B.D)
    (hG : RelOpen (wallBase B b) G)
    (ha : ∀ z ∈ G, WallCurvature B z.2 true ∨ ExposedEuclidean B z.2) :
    Disjoint F G := by
  have hF := hw.hidden.trans hH
  have hc := (isCompact_Icc.prod hB.2.1).of_isClosed_subset hw.closed hF
  apply disjoint_left.mpr
  rintro ⟨t,p⟩ hz hg
  obtain ⟨U,ho,rfl⟩ := hG
  have ht : t ∈ Ioo (-b) b := hg.1.1
  have hn : ∀ᶠ z in 𝓝 (t,p), z ∉ ((H ∩ (J b ×ˢ frontier B.D)) \
      (wallBase B b ∩ U)) := by
    filter_upwards [ho.mem_nhds hg.2,
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with z hu ht'
    exact fun h ↦ h.2 ⟨⟨ht',h.1.2.2⟩,hu⟩
  rcases ha _ hg with hs | he
  · obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 p hg.1.2
    exact hw.avoids_strict (fun _ h ↦ (hF h).2) ht hn.self_of_nhds hρ hs hz
  · exact hw.avoids_exposed hB hc (fun _ h ↦ (hF h).2) ht hn he hz

end RobustWave
