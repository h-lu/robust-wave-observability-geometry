module

public import Solution.Retained

/-! Limits of arbitrary nonclosed sets along a single ultrafilter, with both approximation and compactness properties. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Game

variable {Y ι : Type*} {U : Ultrafilter ι}

theorem pick {l : Filter ι} [l.NeBot] {P : ι → Y → Prop} (h : ∀ᶠ i in l, ∃ y, P i y) :
    ∃ f : ι → Y, ∀ᶠ i in l, P i (f i) := by
  obtain ⟨_,y,_⟩ := h.exists
  let : Nonempty Y := ⟨y⟩
  exact ⟨fun i ↦ Classical.epsilon (P i),h.mono fun _ hi ↦ Classical.epsilon_spec hi⟩

variable [TopologicalSpace Y] {y : Y} {S : Set Y} {L : ι → Set Y}

theorem compact_limit (h : IsCompact S) {f : ι → Y}
    (hf : ∀ᶠ i in U, f i ∈ S) : ∃ y ∈ S, Tendsto f U (𝓝 y) := by
  simp only [Tendsto,←Ultrafilter.coe_map]
  apply isCompact_iff_ultrafilter_le_nhds.mp h
  rw [Ultrafilter.coe_map,le_principal_iff]
  exact hf

def cluster (U : Ultrafilter ι) (L : ι → Set Y) : Set Y :=
  {y | ∀ V ∈ 𝓝 y, ∀ᶠ i in U, ∃ z ∈ L i, z ∈ V}

theorem mem_cluster {f : ι → Y} (hf : Tendsto f U (𝓝 y)) (hs : ∀ᶠ i in U, f i ∈ L i) :
    y ∈ cluster U L :=
  fun _ hv ↦ (hs.and (hf.eventually hv)).mono fun _ h ↦ ⟨_,h.1,h.2⟩

theorem cluster_closed (U : Ultrafilter ι) (L : ι → Set Y) :
    IsClosed (cluster U L) := by
  rw [isClosed_iff_clusterPt]
  intro x hx V hv
  obtain ⟨z,hz,hu⟩ := mem_closure_iff_nhds.mp (mem_closure_iff_clusterPt.mpr hx) _
    (eventually_eventually_nhds.mpr hv)
  exact hu _ hz

theorem cluster_subset (hs : IsClosed S) (hh : ∀ᶠ i in U, L i ⊆ S) :
    cluster U L ⊆ S := by
  intro y hy
  by_contra hn
  obtain ⟨i,hi,z,hz,hh'⟩ := (hh.and (hy _ (hs.isOpen_compl.mem_nhds hn))).exists
  exact hh' (hi hz)

theorem cluster_uniform {P : Y → Prop} (hs : IsCompact S)
    (hh : ∀ y ∈ cluster U L, y ∈ S → ∀ᶠ z in 𝓝 y, P z) :
    ∀ᶠ i in U, ∀ y ∈ L i, y ∈ S → P y := by
  rcases U.em (fun i ↦ ∀ y ∈ L i, y ∈ S → P y) with h|h
  · exact h
  have he : ∀ᶠ i in U, ∃ y ∈ L i, y ∈ S ∧ ¬P y := by simpa using h
  obtain ⟨f,hf⟩ := pick he
  obtain ⟨y,hy,ht⟩ := compact_limit (f:=f) hs (hf.mono fun _ h ↦ h.2.1)
  have hm := hh y (mem_cluster ht (hf.mono fun _ h ↦ h.1)) hy
  obtain ⟨i,hi,hp⟩ := (hf.and (ht.eventually hm)).exists
  exact (hi.2.2 hp).elim

end Game

end RobustWave
