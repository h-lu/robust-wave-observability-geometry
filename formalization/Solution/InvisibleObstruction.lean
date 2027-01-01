module

public import Solution.ObservationZero

/-! The estimates and scalar detection exclude the exact longer-time invisible solutions at their own compact subwindows. These implications need no geometric hypothesis. -/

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
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
variable {H W G R : Set (ℝ × X)} {O Z L : Set X} {k : ℕ}

theorem Invisible.energy_counterexample (hi : Invisible B s R V U) (hB : Admissible B)
    (hb : 0 < b) (hn : 0 < n) (hs : b ≤ s)
    (hW : RelOpen (volumeBase B b) W) (hG : RelOpen (wallBase B b) G)
    (hr : W ∪ G ⊆ R) :
    ∃ M, 0 ≤ M ∧ ∃ A : Potential X n, InBall B b M A ∧
      ∃ w p q h, Energy B b A w p q ∧ NormalTrace B b A w p h ∧
        0 < eNorm B w p q (-b) ∧ energyReadout B b W G w p q h = 0 := by
  obtain ⟨e,he⟩ := unit_axis_nonzero hn
  obtain ⟨A,w,hw,hu,_⟩ := hi.1.lift hB e
  obtain ⟨M,hM,hA⟩ := hB.continuous_bound hw.pot b
  have heq := hw.restrict_time hs
  refine ⟨M,hM,A,hA,_,_,_,_,heq.energy hB,heq.trace hB,?_,?_⟩
  · by_contra! hz
    have hh := hw.unique_energy hB (hb.trans_le hs) (s := -b) ⟨neg_le_neg hs,by linarith⟩ hz
    apply hi.2.1
    intro z h
    exact (smul_eq_zero.mp (((hu z h).eq_of_nhds).symm.trans (hh h))).resolve_right he
  · obtain ⟨N,ho,hN,hz⟩ := hi.2.2
    apply hB.readout_zero hw.reg hW hG ho _ (hr.trans hN)
    intro z h
    have ht : z ∈ J s ×ˢ B.D := ⟨Icc_subset_Icc (neg_le_neg hs) hs h.2.1,h.2.2⟩
    rw [(hu _ ht).eq_of_nhds,hz (show z ∈ N ∩ (J s ×ˢ B.D) from ⟨h.1,ht⟩)]
    exact zero_smul _ _

theorem MovingEnergy.excludes_invisible (h : MovingEnergy B b W G n) (hB : Admissible B)
    (hb : 0 < b) (hn : 0 < n) :
    ∃ Z ⊆ W, IsCompact Z ∧ ∃ Z' ⊆ G, IsCompact Z' ∧
      ∀ s ≥ b, ∀ V U, ¬ Invisible B s (Z ∪ Z') V U := by
  obtain ⟨W₀,G₀,hW,hG,he⟩ := h
  refine ⟨closure W₀,hW.2.2,hW.2.1,closure G₀,hG.2.2,hG.2.1,?_⟩
  intro s hs V U hi
  obtain ⟨M,hM,A,hA,w,p,q,f,hw,hf,hpos,hzero⟩ :=
    hi.energy_counterexample hB hb hn hs hW.1 hG.1 (union_subset_union subset_closure subset_closure)
  obtain ⟨C,_,hc⟩ := he M hM
  have hh := (hc A hA).2 w p q f hw hf
  rw [hzero,mul_zero] at hh
  exact hpos.not_ge hh

theorem AllBalls.moving_excludes (h : AllBalls B b H n) (hB : Admissible B)
    (hb : 0 < b) (hn : 0 < n) (hH : Margin (volumeBase B b) W H) :
    ∃ Z ⊆ W, IsCompact Z ∧ ∀ s ≥ b, ∀ V U, ¬ Invisible B s (Z ∪ ∅) V U := by
  refine ⟨closure H,hH.2.2,hH.2.1,?_⟩
  intro s hs V U hi
  exact hi.no_allBalls hB hb hn hs (hB.volume_measurable hH.1)
    (hH.1.subset.trans (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    (subset_closure.trans subset_union_left) h

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem Massive.invisible (h : Massive B b Z L k) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ V U, Invisible B (b+σ) (J (b+σ) ×ˢ Z) V U := by
  obtain ⟨_,N,σ,_,hσ,h⟩ := h
  obtain ⟨V,U,hi,_⟩ := h N le_rfl
  exact ⟨σ,hσ,V,U,hi⟩

theorem DetectsSmooth.excludes_massive (h : DetectsSmooth B b O) (hB : Admissible B)
    (hb : 0 < b) :
    ∃ Z ⊆ O, IsCompact Z ∧ ∀ L : Set X, ∀ k, ¬ Massive B b Z L k := by
  obtain ⟨O₀,hO,he⟩ := h
  refine ⟨closure O₀,hO.2.2,hO.2.1,?_⟩
  intro L k hm
  obtain ⟨σ,hσ,V,U,hi⟩ := hm.invisible
  have hs : b ≤ b+σ := le_add_of_nonneg_right hσ.le
  apply hi.2.1
  apply hi.1.unique_on_J hB hb hs
  apply he V U (hi.1.shorten hs)
  obtain ⟨N,_,hN,hu⟩ := hi.2.2
  have ht : J b ⊆ J (b+σ) := Icc_subset_Icc (neg_le_neg hs) hs
  exact hu.mono (subset_inter ((Set.prod_mono ht subset_closure).trans hN)
    (Set.prod_mono ht hO.1.subset))

theorem Massive.no_allBalls (hm : Massive B b Z L k) (hB : Admissible B)
    (hb : 0 < b) (hn : 0 < n) (ho : MeasurableSet O) (hd : O ⊆ B.D) (hs : O ⊆ Z) :
    ¬ AllBalls B b (J b ×ˢ O) n := by
  obtain ⟨σ,hσ,V,U,hi⟩ := hm.invisible
  have ht : b ≤ b+σ := le_add_of_nonneg_right hσ.le
  exact hi.no_allBalls hB hb hn ht (measurableSet_Icc.prod ho) (Set.prod_mono Subset.rfl hd)
    (Set.prod_mono (Icc_subset_Icc (neg_le_neg ht) ht) hs)

end RobustWave
