module

public import Solution.Metric

/-! The coordinate metric as a continuous bilinear form, with the exact sums of the statement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}

def gForm (B : Body d X) (p : X) (y : Vec d) : Vec d →L[ℝ] Vec d →L[ℝ] ℝ :=
  ∑ i, ∑ j, metric B p y i j •
    (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)

theorem gForm_apply (B : Body d X) (p : X) (y u v : Vec d) :
    gForm B p y u v = ∑ i, ∑ j, metric B p y i j * u i * v j := by
  simp only [gForm,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    mul_assoc]
  rfl

theorem gForm_axes (B : Body d X) (p : X) (y : Vec d) (i j : Fin d) :
    gForm B p y (axis i) (axis j) = metric B p y i j := by
  rw [gForm_apply]
  exact gram_form B (chartAt (Vec d) p).symm y (axis i) (axis j)

theorem gForm_symm (B : Body d X) (p : X) (y u v : Vec d) :
    gForm B p y u v = gForm B p y v u := by
  rw [gForm_apply,gForm_apply,metric,gram_form,gram_form]
  exact B.g.symm _ _ _

theorem Admissible.metric_smooth (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (i j : Fin d) : ContDiffAt ℝ ∞ (fun z ↦ metric B p z i j) y :=
  (hB.2.2.2.2.1 p i j).contDiffAt ((chartAt (Vec d) p).open_target.mem_nhds hy)

private theorem smooth_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec d → ℝ} (h : ContDiffAt ℝ ∞ f y) (e : E) :
    ContDiffAt ℝ ∞ (fun z ↦ f z • e) y := h.smul contDiffAt_const

set_option synthInstance.maxHeartbeats 85000 in
theorem Admissible.form_smooth (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target) :
    ContDiffAt ℝ ∞ (gForm B p) y :=
  by
    unfold gForm
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
    exact smooth_weight (E := Vec d →L[ℝ] Vec d →L[ℝ] ℝ) (hB.metric_smooth hy i j) _

theorem Admissible.form_entry (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (i j : Fin d) (v : Vec d) :
    fderiv ℝ (fun z ↦ metric B p z i j) y v =
      fderiv ℝ (gForm B p) y v (axis i) (axis j) := by
  have h := ((hB.form_smooth hy).differentiableAt (by simp)).hasFDerivAt
  have hh := ((h.clm_apply (hasFDerivAt_const (axis i) y)).clm_apply
    (hasFDerivAt_const (axis j) y))
  simp only [gForm_axes,ContinuousLinearMap.comp_zero,zero_add] at hh
  exact DFunLike.congr_fun hh.fderiv v

variable [IsManifold (Iₑ d) ∞ X]

theorem gForm_pos (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    {v : Vec d} (hv : v ≠ 0) : 0 < gForm B p y v v := by
  rw [gForm_apply,metric,gram_form]
  have ht := ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective.ne hv)
  rw [map_zero] at ht
  have he := (chart_inv_injective hy).ne ht
  rw [map_zero] at he
  exact B.g.pos _ _ he

theorem gForm_ext (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    {v w : Vec d} (he : ∀ u, gForm B p y v u = gForm B p y w u) : v = w := by
  by_contra hn
  have hp := gForm_pos B hy (sub_ne_zero.mpr hn)
  rw [map_sub (gForm B p y),sub_apply,he,sub_self] at hp
  exact lt_irrefl _ hp

theorem exists_unit (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (hd : 0 < d) : ∃ v, gForm B p y v v = 1 := by
  let e := axis (⟨0,hd⟩ : Fin d)
  have he : e ≠ 0 := by simp [e,axis]
  have hp := gForm_pos B hy he
  let r := Real.sqrt (gForm B p y e e)
  refine ⟨r⁻¹ • e, ?_⟩
  rw [map_smul (gForm B p y),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

end RobustWave
