module

public import Solution.PatchStokes
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Finite smooth cutoffs with compact supports subordinate to prescribed open sets, in particular the straightened patches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {ι : Type*}

theorem finite_partition (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {s : Set X} (hs : IsCompact s) (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hU : s ⊆ ⋃ i, U i) :
    ∃ T : Finset s, ∃ f : T → X → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f i)) ∧
      (∀ i, HasCompactSupport (f i)) ∧ (∀ i, ∃ j, tsupport (f i) ⊆ U j) ∧
      (∀ i x, 0 ≤ f i x) ∧ (∀ x ∈ s, ∑ i, f i x = 1) := by
  classical
  let := ChartedSpace.locallyCompactSpace E X
  have he (x : s) : ∃ K : Set X, IsCompact K ∧ x.val ∈ interior K ∧ ∃ j, K ⊆ U j := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hU x.property)
    obtain ⟨K,hk,hx,hl⟩ := exists_compact_subset (ho j) hj
    exact ⟨K,hk,hx,j,hl⟩
  choose K hk hx hj using he
  obtain ⟨T,hT⟩ := hs.elim_finite_subcover (fun x ↦ interior (K x)) (fun _ ↦ isOpen_interior)
    (fun x hx' ↦ mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  have ht : s ⊆ ⋃ i : T, interior (K i) := by
    intro x hx'
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hT hx')
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hy'⟩
  obtain ⟨g,hg⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) hs.isClosed _
    (fun _ ↦ isOpen_interior) ht
  refine ⟨T,fun i ↦ g i,fun i ↦ (g i).contMDiff,?_,?_,g.nonneg,?_⟩
  · exact fun i ↦ (hk i).of_isClosed_subset (isClosed_tsupport _) ((hg i).trans interior_subset)
  · intro i
    obtain ⟨j,hj'⟩ := hj i
    exact ⟨j,((hg i).trans interior_subset).trans hj'⟩
  · intro x h
    simpa only [finsum_eq_sum_of_fintype] using g.sum_eq_one h

end

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

theorem Admissible.patch_partition [T2Space X] [SecondCountableTopology X]
    (hB : Admissible B) :
    ∃ T : Finset B.D, ∃ f : T → X → ℝ,
      (∀ i, ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (f i)) ∧
      (∀ i, HasCompactSupport (f i)) ∧ (∀ i, ∃ P : Patch B, tsupport (f i) ⊆ P.ψ.target) ∧
      (∀ i x, 0 ≤ f i x) ∧ (∀ x ∈ B.D, ∑ i, f i x = 1) :=
  finite_partition V hB.2.1 (fun P : Patch B ↦ P.ψ.target) (fun P ↦ P.ψ.open_target)
    (fun _ hx ↦ mem_iUnion.mpr (hB.patch hx))

end RobustWave
