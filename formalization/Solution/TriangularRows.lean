module

public import Solution.ReadingLeading

/-! Triangular spanning tests for the separate position and velocity columns. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {A B : ι → E} {C : ℝ}
open Submodule (span)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*}

omit [FiniteDimensional ℝ E]

theorem Covers.filled {A : α → E} (h : ∀ x, ∃ i, A i = x) : Covers A := by
  have hh : Function.Surjective A := h
  simp [Covers,Set.range_eq_univ.mpr hh]

theorem Covers.two {A : α → E × F}
    (h₁ : ∀ a, ∃ i, (A i).1 = a) (h₂ : ∀ b, ∃ i, A i = (0,b)) : Covers A := by
  apply top_unique
  rintro ⟨a,b⟩ _
  obtain ⟨i,hi⟩ := h₁ a
  obtain ⟨j,hj⟩ := h₂ (b-(A i).2)
  have he : (a,b) = A i + A j := by
    rw [hj]
    exact Prod.ext (by simp [hi]) (by simp)
  rw [he]
  exact Submodule.add_mem _ (Submodule.subset_span (mem_range_self i))
    (Submodule.subset_span (mem_range_self j))

theorem Covers.three {A : α → E × F × G}
    (h₁ : ∀ a, ∃ i, (A i).1 = a)
    (h₂ : ∀ b, ∃ i, (A i).1 = 0 ∧ (A i).2.1 = b)
    (h₃ : ∀ c, ∃ i, A i = (0,0,c)) : Covers A := by
  apply top_unique
  rintro ⟨a,b,c⟩ _
  obtain ⟨i,hi⟩ := h₁ a
  obtain ⟨j,hj,hj'⟩ := h₂ (b-(A i).2.1)
  obtain ⟨k,hk⟩ := h₃ (c-((A i).2.2+(A j).2.2))
  have he : (a,b,c) = A i + A j + A k := by
    rw [hk]
    exact Prod.ext (by simp [hi,hj]) (Prod.ext (by simp [hj']) (by simp))
  rw [he]
  have hh (i) : A i ∈ span ℝ (Set.range A) := Submodule.subset_span (mem_range_self i)
  exact Submodule.add_mem _ (Submodule.add_mem _ (hh i) (hh j)) (hh k)

theorem Covers.pair {A : α → E} {B : α → F} {Y : α × Bool → E × F}
    (ha : Covers A) (hb : Covers B) (h₁ : ∀ i, Y (i,false) = (A i,0))
    (h₂ : ∀ i, Y (i,true) = (0,B i)) : Covers Y := by
  let Z := span ℝ (Set.range Y)
  have h₃ : (⊤ : Submodule ℝ E) ≤ Z.comap (LinearMap.inl ℝ E F) := by
    rw [← show span ℝ (Set.range A) = ⊤ from ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (s:=Set.range Y) ⟨_,h₁ i⟩
  have h₄ : (⊤ : Submodule ℝ F) ≤ Z.comap (LinearMap.inr ℝ E F) := by
    rw [← show span ℝ (Set.range B) = ⊤ from hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (s:=Set.range Y) ⟨_,h₂ i⟩
  apply top_unique
  rintro ⟨a,b⟩ _
  have hi : (a,0) ∈ Z := h₃ (Submodule.mem_top)
  have hj : (0,b) ∈ Z := h₄ (Submodule.mem_top)
  exact (show (a,0) + ((0,b) : E × F) = (a,b) by simp) ▸ Z.add_mem hi hj

end Recovery

end RobustWave
