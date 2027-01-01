module

public import Solution.VolterraBound
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact

/-! Fixed point on the closed interval with exponential weighting. Maps are allowed arbitrary representatives outside the interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {b M : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem weighted_fixed_point (hb : -b ≤ b)
    {R : (ℝ → G) → (ℝ → G) → Prop}
    (h : ∀ U, ContinuousOn U (J b) → ∃ V, ContinuousOn V (J b) ∧ R U V)
    (hc : ∀ U V W Z, R U W → R V Z → ∀ D : ℝ, 0 ≤ D →
      (∀ t ∈ J b, dist (U t) (V t) ≤ weight M t * D) →
      ∀ t ∈ J b, dist (W t) (Z t) ≤ weight M t * D / 2) :
    ∃ U V, R U V ∧ EqOn U V (J b) := by
  let U (f : C(↥(Icc (-b) b), G)) (t : ℝ) := weight M t • IccExtend hb f t
  have hu (f : C(↥(Icc (-b) b), G)) : ContinuousOn (U f) (J b) :=
    ((weight_cont M).smul (continuous_IccExtend_iff.mpr f.continuous)).continuousOn
  choose V hv hr using fun f ↦ h (U f) (hu f)
  let Φ (f : C(↥(Icc (-b) b), G)) : C(↥(Icc (-b) b), G) :=
    ⟨fun t ↦ (weight M t)⁻¹ • V f t,
      (((weight_cont M).comp continuous_subtype_val).inv₀ (fun t : ↥(Icc (-b) b) ↦
        (weight_pos M t.1).ne')).smul (continuousOn_iff_continuous_domRestrict.mp (hv f))⟩
  have hΦ : ContractingWith (1/2) Φ := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g ↦
      (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_⟩
    have hj (r : ℝ) (hr : r ∈ J b) : dist (U f r) (U g r) ≤ weight M r * dist f g := by
      unfold U
      rw [IccExtend_of_mem hb f hr,IccExtend_of_mem hb g hr,dist_eq_norm,
        ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos M r),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (f := f) (g := g) ⟨r,hr⟩)
        (weight_pos _ _).le
    have hh := hc _ _ _ _ (hr f) (hr g) (dist f g) dist_nonneg hj t t.2
    change dist ((weight M t)⁻¹ • V f t) ((weight M t)⁻¹ • V g t) ≤ _
    have hp := weight_pos M t
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      ← dist_eq_norm,inv_mul_le_iff₀ hp]
    push_cast
    linarith only [hh]
  let f := ContractingWith.fixedPoint Φ hΦ
  have he : Φ f = f := hΦ.fixedPoint_isFixedPt
  refine ⟨U f,V f,hr f,fun t ht ↦ ?_⟩
  have hej := DFunLike.congr_fun he ⟨t,ht⟩
  change (weight M t)⁻¹ • V f t = f ⟨t,ht⟩ at hej
  unfold U
  rw [IccExtend_of_mem hb f ht,← hej,smul_inv_smul₀ (weight_pos M t).ne']

end RobustWave
