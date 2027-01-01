module

public import Solution.StrongUnique
public import Solution.Observations

/-! From a fixed observation estimate for all ball sizes to scalar detection. The counterexample may be specified on a strictly longer interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}

section
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {S T : Set Y}
theorem RelOpen.measurable (h : RelOpen S T) (hs : MeasurableSet S) : MeasurableSet T := by
  obtain ⟨U,ho,rfl⟩ := h
  exact hs.inter ho.measurableSet
end

theorem unit_axis_nonzero {n : ℕ} (hn : 0 < n) : ∃ e : Vec n, e ≠ 0 := by
  exact ⟨axis ⟨0,hn⟩,by simp [axis]⟩

variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

variable {H R G : Set (ℝ × X)} {O : Set X}

omit [IsManifold (Iₑ d) ∞ X] in
theorem ClassicalWave.shorten (hw : ClassicalWave B s V U) (h : b ≤ s) :
    ClassicalWave B b V U := by
  have ht : J b ⊆ J s := Icc_subset_Icc (neg_le_neg h) h
  have he {f} (hf : Smooth B s f) : Smooth B b f := by
    obtain ⟨R,ho,hs,hr⟩ := hf
    exact ⟨R,ho,(prod_mono ht Subset.rfl).trans hs,hr⟩
  exact ⟨he hw.1,he hw.2.1,fun _ hh ↦ hw.2.2.1 _ (ht hh),fun _ hh ↦ hw.2.2.2 _ (ht hh)⟩


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem StrongEquation.detect (hw : StrongEquation B s A w) (hB : Admissible B)
    (hb : 0 < b) (hs : b ≤ s) (h : AllBalls B b H n) (hm : MeasurableSet H)
    (hz : EqOn w 0 H) : EqOn w 0 (J s ×ˢ B.D) := by
  obtain ⟨M,hM,hA⟩ := hB.continuous_bound hw.pot b
  obtain ⟨C,_,he⟩ := h M hM
  have hx := he A hA w _ ((hw.restrict_time hs).weak hB)
  rw [l2_zero_of_eqOn hm hz,mul_zero] at hx
  exact hw.unique_weak hB (lt_of_lt_of_le hb hs) ⟨neg_le_neg hs,by linarith⟩ hx

theorem AllBalls.classical (h : AllBalls B b H n) (hB : Admissible B)
    (hb : 0 < b) (hn : 0 < n) (hm : MeasurableSet H) (hH : H ⊆ J b ×ˢ B.D)
    (hs : b ≤ s) (hw : ClassicalWave B s V U) (hz : EqOn U 0 H) :
    EqOn U 0 (J s ×ˢ B.D) := by
  obtain ⟨e,he⟩ := unit_axis_nonzero hn
  obtain ⟨A,w,ha,hu,_⟩ := hw.lift hB e
  have hi : H ⊆ J s ×ˢ B.D :=
    hH.trans (prod_mono (Icc_subset_Icc (neg_le_neg hs) hs) Subset.rfl)
  have hh : EqOn w 0 H := by
    intro z h'
    rw [(hu z (hi h')).eq_of_nhds,hz h']
    exact zero_smul _ _
  have hh' := ha.detect hB hb hs h hm hh
  intro z h'
  exact (smul_eq_zero.mp (((hu z h').eq_of_nhds).symm.trans (hh' h'))).resolve_right he

theorem WithMargin.detectsSmooth (h : WithMargin B b O n) (hB : Admissible B)
    (hb : 0 < b) (hn : 0 < n) : DetectsSmooth B b O := by
  obtain ⟨Z,hz,he⟩ := h
  exact ⟨Z,hz,fun _ _ hw ↦ he.classical hB hb hn
    (measurableSet_Icc.prod (hz.1.measurable hB.2.1.isClosed.measurableSet))
    (prod_mono Subset.rfl hz.1.subset) le_rfl hw⟩

theorem ClassicalWave.unique_on_J (hw : ClassicalWave B s V U) (hB : Admissible B)
    (hb : 0 < b) (hs : b ≤ s) (hz : EqOn U 0 (J b ×ˢ B.D)) :
    EqOn U 0 (J s ×ˢ B.D) := by
  obtain ⟨e,he⟩ := unit_axis_nonzero (by decide : 0 < 1)
  obtain ⟨A,w,ha,hu,_⟩ := hw.lift hB e
  have hi : J b ⊆ J s := Icc_subset_Icc (neg_le_neg hs) hs
  have ht : (0 : ℝ) ∈ J b := ⟨by linarith,hb.le⟩
  have hh (x : X) (hx : x ∈ B.D) : (fun t ↦ w (t,x)) =ᶠ[𝓝 0] (0 : ℝ → Vec 1) := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hb) hb] with t h
    rw [(hu (t,x) ⟨hi h,hx⟩).eq_of_nhds,hz (show (t,x) ∈ J b ×ˢ B.D from ⟨h,hx⟩)]
    exact zero_smul _ _
  have hh' : EqOn w 0 (J s ×ˢ B.D) := by
    apply ha.unique_from_states hB (hb.trans_le hs) (hi ht)
    · rw [l2_eq_zero_iff ((ha.test (hi ht)).memLp hB.volumeFacts)]
      exact hB.volumeFacts.ae_mem.mono fun _ hx ↦ (hh _ hx).eq_of_nhds
    · rw [l2_eq_zero_iff ((dt_test ha.reg ha.boundary (hb.trans_le hs) (hi ht)).memLp hB.volumeFacts)]
      filter_upwards [hB.volumeFacts.ae_mem] with x hx
      exact (hh x hx).deriv_eq.trans (by simp)
  intro z h'
  exact (smul_eq_zero.mp (((hu z h').eq_of_nhds).symm.trans (hh' h'))).resolve_right he

theorem Invisible.no_allBalls (hi : Invisible B s R V U) (hB : Admissible B)
    (hb : 0 < b) (hn : 0 < n) (hs : b ≤ s) (hm : MeasurableSet H)
    (hH : H ⊆ J b ×ˢ B.D) (hr : H ⊆ R) : ¬ AllBalls B b H n := by
  intro h
  obtain ⟨q,_,hq,hq'⟩ := hi.2.2
  exact hi.2.1 (h.classical hB hb hn hm hH hs hi.1 (hq'.mono
    (subset_inter (hr.trans hq) (hH.trans
      (prod_mono (Icc_subset_Icc (neg_le_neg hs) hs) Subset.rfl)))))

theorem Invisible.no_detection (hi : Invisible B s R V U) (hB : Admissible B)
    (hb : 0 < b) (hs : b ≤ s) (h : DetectsSmooth B b O)
    (hr : J b ×ˢ O ⊆ R) : False := by
  obtain ⟨q,_,hq,hq'⟩ := hi.2.2
  obtain ⟨Z,hz,he⟩ := h
  have h₀ : J b ×ˢ Z ⊆ J s ×ˢ B.D := prod_mono (Icc_subset_Icc (neg_le_neg hs) hs) hz.1.subset
  have h₁ : J b ×ˢ Z ⊆ R := (prod_mono Subset.rfl (subset_closure.trans hz.2.2)).trans hr
  exact hi.2.1 (hi.1.unique_on_J hB hb hs (he V U (hi.1.shorten hs)
    (hq'.mono (subset_inter (h₁.trans hq) h₀))))

end RobustWave
