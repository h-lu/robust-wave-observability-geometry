module

public import Solution.GraphCriterion
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A linear functional bounded by an arbitrary Hilbert seminorm has a representative in the specified Hilbert space. No injectivity of the test map is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

theorem inner_repr_of_bound {A E : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (I : A →ₗ[ℝ] E)
    (F : A →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ x, |F x| ≤ C * ‖I x‖) :
    ∃ v : E, ∀ x, F x = ⟪v,I x⟫ := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective I.rangeRestrict I.range_rangeRestrict
  have he (x : LinearMap.range I) : I (g x) = (x : E) :=
    congrArg Subtype.val (DFunLike.congr_fun hg x)
  let L := (F.comp g).mkContinuous C (fun x ↦ by
    rw [LinearMap.comp_apply,Real.norm_eq_abs]
    exact (h _).trans_eq (by rw [he]; rfl))
  obtain ⟨G,hG,_⟩ := exists_extension_norm_eq (LinearMap.range I) L
  refine ⟨(InnerProductSpace.toDual ℝ _).symm G,fun x ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have hz := h (g (I.rangeRestrict x) - x)
  rw [map_sub,map_sub,he] at hz
  change |F (g (I.rangeRestrict x)) - F x| ≤ C * ‖I x - I x‖ at hz
  simp only [sub_self,norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hz
  exact hz.symm.trans (hG (I.rangeRestrict x)).symm

end RobustWave
