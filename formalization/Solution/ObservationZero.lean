module

public import Solution.Detection

/-! Spatial and temporal derivatives of a relatively zero path, including the normal trace at the physical wall. The interior accumulates at every boundary point by the frozen admissibility assumption. -/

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

theorem Admissible.zero_field_deriv (hB : Admissible B)
    (hu : ContMDiff (Iₑ d) 𝓘(ℝ,E) ∞ u) (hx : x ∈ B.D)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ B.D → u y = 0) :
    fderiv ℝ (u ∘ (chartAt (Vec d) x).symm) (chartAt (Vec d) x x) = 0 := by
  let c := chartAt (Vec d) x
  have ht := mem_chart_source (Vec d) x
  have hh := ((field_reg_at ht (hu x)).fderiv_right (m := ∞) (by simp)).continuousAt
  have hc : ContinuousAt (fun y ↦ fderiv ℝ (u ∘ c.symm) (c y)) x :=
    hh.comp (c.continuousAt ht)
  have hi : ∃ᶠ y in 𝓝 x, y ∈ interior B.D :=
    mem_closure_iff_frequently.mp (by rwa [hB.2.2.2.1])
  apply tendsto_nhds_unique_of_frequently_eq hc.tendsto tendsto_const_nhds
  apply (hi.and_eventually ((c.open_source.eventually_mem ht).and hz.eventually_nhds)).mono
  rintro y ⟨hy,hy',hn⟩
  have he : u =ᶠ[𝓝 y] (0 : X → E) := by
    filter_upwards [isOpen_interior.mem_nhds hy,hn] with z h h'
    exact h' (interior_subset h)
  have hf : (u ∘ c.symm) =ᶠ[𝓝 (c y)] (0 : Vec d → E) := by
    apply he.comp_tendsto (g := c.symm)
    simpa only [c.left_inv hy'] using (c.symm.continuousAt (c.map_source hy')).tendsto
  exact hf.fderiv_eq.trans (by simp)

variable {W G N : Set (ℝ × X)}

omit [IsManifold (Iₑ d) ∞ X] in
theorem zero_time_deriv (ho : IsOpen N) (hz : EqOn w 0 (N ∩ (J b ×ˢ B.D)))
    (hn : z ∈ N) (ht : z ∈ volumeBase B b) : dt w z = 0 := by
  have hs : ∀ᶠ r in 𝓝 z.1, (r,z.2) ∈ N :=
    (continuousAt_id.prodMk continuousAt_const).eventually (ho.eventually_mem hn)
  have he : (fun r ↦ w (r,z.2)) =ᶠ[𝓝 z.1] (0 : ℝ → Vec n) := by
    filter_upwards [hs,Icc_mem_nhds ht.1.1 ht.1.2] with r hr hr'
    exact hz ⟨hr,hr',ht.2⟩
  exact he.deriv_eq.trans (by simp)

theorem Admissible.zero_space_deriv (hB : Admissible B)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (ho : IsOpen N) (hz : EqOn w 0 (N ∩ (J b ×ˢ B.D)))
    (hn : z ∈ N) (ht : z ∈ J b ×ˢ B.D) :
    gradLength B w z = 0 ∧ traceD B w z = 0 := by
  have hs : ∀ᶠ y in 𝓝 z.2, (z.1,y) ∈ N :=
    (continuousAt_const.prodMk continuousAt_id).eventually (ho.eventually_mem hn)
  have he := hB.zero_field_deriv (space_reg hw z.1) ht.2
    (hs.mono fun y hy hh ↦ hz ⟨hy,ht.1,hh⟩)
  simp [gradLength,gradSize,traceD,normalD,he]


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.volume_measurable (hB : Admissible B) (hW : RelOpen (volumeBase B b) W) :
    MeasurableSet W :=
  hW.measurable (measurableSet_Ioo.prod hB.2.1.isClosed.measurableSet)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem wall_measurable (hG : RelOpen (wallBase B b) G) : MeasurableSet G :=
  hG.measurable (measurableSet_Ioo.prod isClosed_frontier.measurableSet)

theorem Admissible.readout_zero (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hW : RelOpen (volumeBase B b) W) (hG : RelOpen (wallBase B b) G)
    (ho : IsOpen N) (hz : EqOn w 0 (N ∩ (J b ×ˢ B.D))) (hs : W ∪ G ⊆ N) :
    energyReadout B b W G w (dt w) (gradLength B w) (traceD B w) = 0 := by
  have hm : W ⊆ J b ×ˢ B.D := hW.subset.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hm' : G ⊆ J b ×ˢ B.D := hG.subset.trans (prod_mono Ioo_subset_Icc_self hB.frontier_sub)
  have hv := hB.volume_measurable hW
  have hu : EqOn w 0 W := hz.mono (subset_inter (subset_union_left.trans hs) hm)
  have hp : EqOn (dt w) 0 W := fun _ h ↦ zero_time_deriv ho hz (hs (.inl h)) (hW.subset h)
  have hq : EqOn (gradLength B w) 0 W :=
    fun _ h ↦ (hB.zero_space_deriv hw ho hz (hs (.inl h)) (hm h)).1
  have hn : EqOn (traceD B w) 0 G :=
    fun _ h ↦ (hB.zero_space_deriv hw ho hz (hs (.inr h)) (hm' h)).2
  rw [energyReadout,l2_zero_of_eqOn hv hu,l2_zero_of_eqOn hv hp,l2_zero_of_eqOn hv hq,
    l2_zero_of_eqOn (wall_measurable hG) hn]
  simp

end RobustWave
