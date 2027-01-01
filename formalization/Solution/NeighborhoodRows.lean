module

public import Solution.ProperColumns

/-! Common lists of columns and uniform tests for families indexed by two Banach-valued initial components. -/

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {α : Type*} {H D : Type*} [TopologicalSpace H] [TopologicalSpace D] {x : D}

theorem joint_columns {u : α → E} {v : α → F} (hu : Covers u) (hv : Covers v) :
    ∃ k, ∃ w : Fin k → α, Covers (u ∘ w) ∧ Covers (v ∘ w) := by
  obtain ⟨j,a,ha⟩ := finite_columns hu
  obtain ⟨k,b,hb⟩ := finite_columns hv
  let e := (Fintype.equivFin (Fin j ⊕ Fin k)).symm
  refine ⟨_,Sum.elim a b ∘ e,ha.larger ?_,hb.larger ?_⟩
  · intro i
    obtain ⟨l,hl⟩ := e.surjective (Sum.inl i)
    exact ⟨l,by simp [hl]⟩
  intro i
  obtain ⟨l,hl⟩ := e.surjective (Sum.inr i)
  exact ⟨l,by simp [hl]⟩

omit [FiniteDimensional ℝ E] in
theorem Solves.mono (h : Solves C A) {D : ℝ} (he : C ≤ D) : Solves D A := by
  intro z
  obtain ⟨c,hc,hz⟩ := h z
  exact ⟨c,hc.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),hz⟩

theorem stable_columns {U : H × D → E} (hu : Continuous U) {v : ι → H}
    (h : Covers (fun i ↦ U (v i,x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (v,x), Solves C (fun i ↦ U (z.1 i,z.2)) := by
  obtain ⟨C,hC,hc⟩ := h.surround
  have ht : Continuous (fun z : (ι → H) × D ↦ fun i ↦ U (z.1 i,z.2)) :=
    continuous_pi (fun i ↦ hu.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd))
  exact ⟨C,hC,ht.continuousAt.eventually hc⟩

end Recovery

end RobustWave
