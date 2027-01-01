module

public import Solution.VectorGreen

/-! The induced volume sees every relatively open neighborhood in D, including near the wall. The area sees each open piece of the physical wall. -/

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

theorem Induced.positive_near {k : ℕ} {μ : Measure X} {S : Set X}
    (hμ : Induced B k S μ) {U : Set (Vec k)} {ψ : Vec k → X}
    (h : Param (d := d) S ψ U) (hc : ContinuousOn (areaFactor B ψ) U)
    {O : Set X} (ho : IsOpen O) {y : Vec k} (hy : y ∈ U) (hy' : ψ y ∈ O) :
    0 < μ O := by
  have he := (h.reg.continuousOn.continuousAt (h.op.mem_nhds hy)).preimage_mem_nhds (ho.mem_nhds hy')
  obtain ⟨G,hG,hgo,hyg⟩ := mem_nhds_iff.mp (inter_mem (h.op.mem_nhds hy) he)
  have hs := hG.trans inter_subset_left
  have hg := hgo.measurableSet
  apply lt_of_lt_of_le _ (measure_mono (image_subset_iff.mpr (hG.trans inter_subset_right)))
  rw [hμ.2.2 ψ U h.op h.inj h.maps h.reg h.immersion G hs hg]
  apply pos_of_ne_zero
  intro hz
  have hh := (lintegral_eq_zero_iff' (((hc.mono hs).aemeasurable (μ := volume) hg).ennreal_ofReal)).mp hz
  have : (ae (volume.restrict G)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (hgo.measure_pos volume ⟨y,hyg⟩).ne')
  obtain ⟨z,hz₁,hz₂⟩ := ((ae_restrict_mem hg).and hh).exists
  exact (ENNReal.ofReal_pos.mpr (h.positive B (hs hz₁))).ne' hz₂

variable [IsManifold (Iₑ d) ∞ X] {O : Set X}

theorem Admissible.volume_pos (hB : Admissible B) (ho : IsOpen O)
    (hh : (O ∩ B.D).Nonempty) : 0 < B.vol O := by
  obtain ⟨x,hx,hx'⟩ := hh
  rw [← hB.2.2.2.1] at hx'
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx' O ho hx
  cases d with
  | zero => exact (by have := hB.1; omega : False).elim
  | succ m =>
    obtain ⟨P,hp⟩ := hB.patch (interior_subset hy')
    have he : y ∈ P.ψ '' P.interiorSet := by rw [P.interior_image]; exact ⟨hp,hy'⟩
    obtain ⟨z,hz,rfl⟩ := he
    exact hB.2.2.2.2.2.2.1.positive_near P.volume_param (P.volume_cont hB) ho hz hy

theorem Admissible.area_pos [T2Space X] (hB : Admissible B) (ho : IsOpen O)
    (hh : (O ∩ frontier B.D).Nonempty) : 0 < B.area O := by
  obtain ⟨x,hx,hx'⟩ := hh
  cases d with
  | zero => exact (by have := hB.1; omega : False).elim
  | succ m =>
    obtain ⟨P,hp⟩ := hB.patch (hB.frontier_sub hx')
    have he : x ∈ P.edge '' P.edgeSet := by rw [P.edge_image hB]; exact ⟨hp,hx'⟩
    obtain ⟨z,hz,rfl⟩ := he
    have hm : Induced B m (frontier B.D) B.area := hB.2.2.2.2.2.2.2
    exact hm.positive_near (P.edge_param hB) (P.edge_cont hB) ho hz hx

omit [NormedSpace ℝ E] in
theorem Admissible.eqOn_of_ae (hB : Admissible B) {v : X → E}
    (hu : Continuous u) (hv : Continuous v) (he : u =ᵐ[B.vol] v) : EqOn u v B.D := by
  intro x hx
  by_contra hn
  have hh := hB.volume_pos (isOpen_ne_fun hu hv) ⟨x,hn,hx⟩
  exact hh.ne' (ae_iff.mp he)

omit [NormedSpace ℝ E] in
theorem Admissible.eqOn_of_l2_zero (hB : Admissible B)
    (hu : Continuous u) (hm : MemLp u 2 B.vol) (hz : l2 B.vol u = 0) : EqOn u 0 B.D :=
  hB.eqOn_of_ae hu continuous_zero ((l2_eq_zero_iff hm).mp hz)

end RobustWave
