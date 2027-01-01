module

public import Solution.RowMaps

/-! A bounded right inverse for a list of columns persists on a neighborhood of all its entries. -/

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

def Covers (A : ι → E) := span ℝ (Set.range A) = ⊤

def Solves (C : ℝ) (A : ι → E) : Prop :=
  ∀ z, ∃ c : ι → ℝ, ‖c‖ ≤ C * ‖z‖ ∧ ∑ i, c i • A i = z

omit [FiniteDimensional ℝ E] in
theorem Solves.covers (h : Solves C A) : Covers A := by
  unfold Covers
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top]
  exact fun z ↦ let ⟨c,_,he⟩ := h z; ⟨c,he⟩

def combine (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (ι → E) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] E) where
  toFun A := (Fintype.linearCombination ℝ A).toContinuousLinearMap
  map_add' A B := by
    ext1 c
    change ∑ i, c i • (A i + B i) = (∑ i, c i • A i) + ∑ i, c i • B i
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' r A := by
    ext1 c
    change ∑ i, c i • r • A i = r • ∑ i, c i • A i
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm ..

theorem Covers.surround (h : Covers A) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ B in 𝓝 A, Solves C B := by
  obtain ⟨R,hr⟩ := (Fintype.linearCombination ℝ A).exists_rightInverse_of_surjective
    ((Fintype.range_linearCombination ..).trans h)
  let S := R.toContinuousLinearMap
  let F (B : ι → E) := (combine ι E B).comp S
  have he : F A = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext fun x ↦
    LinearMap.congr_fun hr x
  have hc : Continuous F :=
    (combine ι E).continuous_of_finiteDimensional.clm_comp continuous_const
  have hp : Continuous fun B ↦ ‖F B - ContinuousLinearMap.id ℝ E‖ :=
    (hc.sub continuous_const).norm
  refine ⟨2*‖S‖+1,by positivity,?_⟩
  filter_upwards [hp.continuousAt.eventually (gt_mem_nhds
    (show ‖F A - ContinuousLinearMap.id ℝ E‖ < 1/2 by rw [he,sub_self,norm_zero]; norm_num))]
    with B hB
  have hb (x : E) : ‖x‖ ≤ 2*‖F B x‖ := by
    have hx : ‖F B x - x‖ ≤ (1/2)*‖x‖ := ((F B - ContinuousLinearMap.id ℝ E).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _))
    have hl := norm_sub_norm_le x (F B x)
    rw [norm_sub_rev] at hl
    linarith
  have hi : Function.Injective (F B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    simpa [hx] using hb x
  have hs : Function.Surjective (F B) :=
    LinearMap.injective_iff_surjective (f := (F B).toLinearMap) |>.mp hi
  intro z
  obtain ⟨x,rfl⟩ := hs z
  refine ⟨S x,?_,rfl⟩
  exact (S.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hb x) (norm_nonneg S)).trans
    (by nlinarith [norm_nonneg (F B x)]))


theorem finite_columns {α : Type*} {A : α → E} (h : Covers A) :
    ∃ k : ℕ, ∃ v : Fin k → α, Covers (A ∘ v) := by
  classical
  obtain ⟨s,hs,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range A)
  choose v hv using (fun i : s ↦ hs i.property)
  let e := (Fintype.equivFin s).symm
  refine ⟨_, v ∘ e,?_⟩
  have hi : Set.range (A ∘ (v ∘ e)) = (s : Set E) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      simp only [Function.comp_apply,hv]
      exact (e i).property
    intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,(hv _).trans (congrArg Subtype.val hi)⟩
  unfold Covers
  rw [hi,he]
  exact h

omit [FiniteDimensional ℝ E] in
theorem Covers.larger {α β : Type*} {A : α → E} {B : β → E} (h : Covers A)
    (he : ∀ i, ∃ j, B j = A i) : Covers B :=
  top_unique (h.symm.le.trans (Submodule.span_mono (by rintro _ ⟨a,rfl⟩; exact he a)))

end Recovery

end RobustWave
