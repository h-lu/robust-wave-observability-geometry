module

public import Solution.PieceComparison

/-! Pointwise reconstruction of the L² core map by the finite smooth partition, summed component by component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B}

omit [IsManifold Iₘ ∞ X] [SecondCountableTopology X] in
theorem Piece.sum_ae (C : Piece B) (u : Core hB n) :
    (∑ i, C.part i u : Lp (Vec n) 2 B.vol) =ᵐ[B.vol] fun x ↦ C.χ x • u.rep x := by
  have h : ∀ᵐ x ∂B.vol, ∀ i, C.part i u x = C.chunk i u.rep x :=
    ae_all_iff.mpr fun i ↦ C.part_ae i u
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ C.part i u),h] with x he hx
  rw [he,Finset.sum_apply]
  simp_rw [hx]
  exact C.chunk_sum _ _

omit [IsManifold Iₘ ∞ X] [SecondCountableTopology X] in
theorem Core.regroup {ι : Type*} [Fintype ι] (C : ι → Piece B)
    (h : ∀ x ∈ B.D, ∑ i, (C i).χ x = 1) :
    ⇑(Core.valL hB n) = ∑ i, ∑ k, ((C i).part k : Core hB n → Lp (Vec n) 2 B.vol) := by
  funext u
  simp only [Finset.sum_apply]
  have H : ∀ᵐ x ∂B.vol, ∀ i,
      (∑ k, (C i).part k u : Lp (Vec n) 2 B.vol) x = (C i).χ x • u.rep x :=
    ae_all_iff.mpr fun i ↦ (C i).sum_ae u
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i ↦ ∑ k, (C i).part k u),H,u.valL_ae,hB.volumeFacts.ae_mem] with x h₁ h₂ h₃ hx
  rw [h₁,Finset.sum_apply,h₃]
  simp_rw [h₂]
  rw [← Finset.sum_smul,h x hx,one_smul]

theorem compact_finsum {A G ι : Type*} [AddCommMonoid A] [TopologicalSpace A]
    [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G] [Fintype ι]
    (f : ι → A → G) (hf : ∀ i, IsCompactOperator (f i)) : IsCompactOperator (∑ i, f i) :=
  Finset.sum_induction f IsCompactOperator (fun _ _ ↦ IsCompactOperator.add) isCompactOperator_zero
    (fun i _ ↦ hf i)

end RobustWave
