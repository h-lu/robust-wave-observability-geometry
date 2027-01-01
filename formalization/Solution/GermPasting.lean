module

public import Solution.GermInverse

/-! An explicit gluing principle for a compatible family of germs along a compact set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)



theorem paste_germs {Z F ι : Type*} [TopologicalSpace Z] [RegularSpace Z] [Nonempty F]
    {D : Set Z} (hd : IsCompact D)
    (U : ι → Set Z) (f : ι → Z → F)
    (hu : ∀ z ∈ D, ∃ i, U i ∈ 𝓝 z)
    (he : ∀ z ∈ D, ∀ i j, z ∈ U i → z ∈ U j → f i =ᶠ[𝓝 z] f j) :
    ∃ g : Z → F, ∀ z ∈ D, ∀ i, z ∈ U i → g =ᶠ[𝓝 z] f i := by
  classical
  have hh (x : D) : ∃ (K : Set Z) (i : ι), K ∈ 𝓝 x.val ∧ IsClosed K ∧ K ⊆ U i := by
    obtain ⟨i,hi⟩ := hu _ x.2
    obtain ⟨K,hk,hc,hs⟩ := exists_mem_nhds_isClosed_subset hi
    exact ⟨K,i,hk,hc,hs⟩
  choose K i hk hc hs using hh
  obtain ⟨T,hT⟩ := hd.elim_finite_subcover (fun x ↦ interior (K x)) (fun _ ↦ isOpen_interior)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,mem_interior_iff_mem_nhds.mpr (hk ⟨z,hz⟩)⟩)
  let g := fun y ↦ Classical.epsilon fun v ↦ ∃ x : T, y ∈ K x ∧ f (i x) y = v
  refine ⟨g,?_⟩
  intro z hz j hj
  obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hT hz)
  have heq : ∀ᶠ y in 𝓝 z, ∀ u : T, y ∈ K u → f (i u) y = f j y := by
    rw [eventually_all]
    intro u
    by_cases h : z ∈ K u
    · exact (he z hz (i u) j (hs u h) hj).mono fun _ he' _ ↦ he'
    · exact ((hc u).isOpen_compl.eventually_mem h).mono fun _ hy hh' ↦ (hy hh').elim
  filter_upwards [heq,mem_interior_iff_mem_nhds.mp hx'] with y hy hy'
  have hh' : ∃ v, ∃ u : T, y ∈ K u ∧ f (i u) y = v :=
    ⟨_,⟨x,hx⟩,hy',rfl⟩
  obtain ⟨u,hu',hu''⟩ := Classical.epsilon_spec hh'
  exact hu''.symm.trans (hy u hu')

end Rays

end RobustWave
