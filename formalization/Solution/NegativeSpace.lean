module

public import Solution.EnergySpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Riesz representatives of the audited dual functionals. The norm and path topology are exactly those of minusOne, regardless of values on non-tests. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {u v w : X → Vec n}

variable {ℓ m : (X → Vec n) → ℝ} {b t : ℝ}
open Core

namespace DualData

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem zero_apply (h : DualData B ℓ) : ℓ 0 = 0 := by
  simpa using (h.1 0 0 (test_zero B n) (test_zero B n) 1).symm

def restriction (h : DualData B ℓ) (hB : Admissible B) : Core hB n →ₗ[ℝ] ℝ where
  toFun f := ℓ f.rep
  map_add' f g := by simpa using h.1 _ _ f.test g.test 1
  map_smul' r f := by
    simpa [h.zero_apply] using h.1 _ 0 f.test (test_zero B n) r

def linear (h : DualData B ℓ) (hB : Admissible B) : H₀ hB n →L[ℝ] ℝ :=
  Core.lift ((h.restriction hB).mkContinuous (minusOne B ℓ) fun f ↦ by
    rw [Real.norm_eq_abs,f.norm_eq]
    exact h.apply_le hB f.test)

@[simp] theorem linear_embed (h : DualData B ℓ) (f : Core hB n) :
    h.linear hB (embed hB n f) = ℓ f.rep :=
  lift_apply _ _

theorem linear_norm (h : DualData B ℓ) (hB : Admissible B) :
    ‖h.linear hB‖ = minusOne B ℓ := by
  refine le_antisymm ((h.linear hB).opNorm_le_bound (minusOne_nonneg _ _) fun u ↦ ?_)
    (minusOne_le (norm_nonneg (h.linear hB)) fun φ hφ hφ' ↦ ?_)
  · refine ind (P := fun x ↦ ‖h.linear hB x‖ ≤ minusOne B ℓ * ‖x‖) u ?_ ?_
    · exact isClosed_le (h.linear hB).continuous.norm (continuous_const.mul continuous_id.norm)
    intro f
    rw [linear_embed,LinearIsometry.norm_map,f.norm_eq,Real.norm_eq_abs]
    exact h.apply_le hB f.test
  · have hh := (h.linear hB).le_opNorm (embed hB n (ofTest hB hφ))
    rw [linear_embed,rep_ofTest,Real.norm_eq_abs,LinearIsometry.norm_map,norm_eq,rep_ofTest] at hh
    exact hh.trans (mul_le_of_le_one_right (norm_nonneg (h.linear hB)) hφ')

def riesz (h : DualData B ℓ) (hB : Admissible B) : H₀ hB n :=
  (InnerProductSpace.toDual ℝ _).symm (h.linear hB)

theorem riesz_norm (h : DualData B ℓ) (hB : Admissible B) :
    ‖h.riesz hB‖ = minusOne B ℓ := by
  rw [riesz,LinearIsometryEquiv.norm_map,h.linear_norm]

@[simp] theorem riesz_embed (h : DualData B ℓ) (f : Core hB n) :
    ⟪h.riesz hB, embed hB n f⟫ = ℓ f.rep := by
  rw [riesz,InnerProductSpace.toDual_symm_apply,linear_embed]

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem sub (h : DualData B ℓ) (h' : DualData B m) : DualData B (ℓ - m) := by
  constructor
  · intro f g hf hg r
    rw [Pi.sub_apply,h.1 _ _ hf hg,h'.1 _ _ hf hg,Pi.sub_apply,Pi.sub_apply]
    ring
  obtain ⟨c,hc,H⟩ := h.2
  obtain ⟨d,hd,K⟩ := h'.2
  refine ⟨c+d,add_nonneg hc hd, fun f hf ↦ ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (H f hf) (K f hf))

theorem riesz_ext {a c : H₀ hB n}
    (he : ∀ f : Core hB n, ⟪a,embed hB n f⟫ = ⟪c,embed hB n f⟫) : a = c := by
  refine ext_inner_right ℝ fun w ↦ ?_
  refine ind (P := fun x ↦ ⟪a,x⟫ = ⟪c,x⟫) w ?_ he
  exact isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)

theorem riesz_sub (h : DualData B ℓ) (h' : DualData B m) (hB : Admissible B) :
    h.riesz hB - h'.riesz hB = (h.sub h').riesz hB := by
  apply riesz_ext
  intro f
  rw [inner_sub_left,riesz_embed,riesz_embed,riesz_embed,Pi.sub_apply]

theorem riesz_pair {p : ℝ × X → Vec n} {U : Lp (Vec n) 2 B.vol}
    (h : DualData B (pair B p t)) (hp : (fun x ↦ p (t,x)) =ᵐ[B.vol] U)
    (hB : Admissible B) :
    h.riesz hB = (H₀.value hB n).adjoint U := by
  apply riesz_ext
  intro f
  rw [riesz_embed,ContinuousLinearMap.adjoint_inner_left,H₀.value_embed]
  exact pair_rep hp (f.test.memLp hB.volumeFacts)

end DualData

theorem DualPath.realize {v : ℝ → (X → Vec n) → ℝ} (h : DualPath B b v) (hB : Admissible B) :
    ∃ F : ℝ → H₀ hB n, ContinuousOn F (J b) ∧
      ∀ t ∈ J b, ‖F t‖ = minusOne B (v t) ∧
        ∀ f : Core hB n, ⟪F t,embed hB n f⟫ = v t f.rep := by
  classical
  let F : ℝ → H₀ hB n := fun t ↦ if h' : t ∈ J b then (h t h').1.riesz hB else 0
  have he : ∀ t, ∀ ht : t ∈ J b, F t = (h t ht).1.riesz hB :=
    fun t ht ↦ dite_eq_left ht
  refine ⟨F,fun t ht ↦ ?_,fun t ht ↦ ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine (h t ht).2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he s hs,he t ht,DualData.riesz_sub,DualData.riesz_norm]
  · rw [he t ht]
    exact ⟨(h t ht).1.riesz_norm hB,(h t ht).1.riesz_embed⟩

end RobustWave
