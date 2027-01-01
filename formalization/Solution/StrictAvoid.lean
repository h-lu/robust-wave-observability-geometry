module

public import Solution.Witness

/-! Measured-wall avoidance in Theorem 2.4 at strictly curved points, for general charted bodies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

theorem hess_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : ℝ × Vec d → Y} {a : ℝ × Vec d} (he : f =ᶠ[𝓝 a] g)
    (B : Body d X) (p : X) (u v : ℝ × Vec d) :
    hess B p f a u v = hess B p g a u v := by
  have hv : (fun z ↦ fderiv ℝ f z v) =ᶠ[𝓝 a] (fun z ↦ fderiv ℝ g z v) :=
    (he.fderiv (𝕜 := ℝ)).mono fun _ h ↦ DFunLike.congr_fun h v
  rw [hess,hess,he.fderiv_eq,hv.fderiv_eq]

/-- Realize a spatial defining function on the ambient manifold near its chart center. -/
def wallTest (p : X) (ρ : Vec d → ℝ) (z : ℝ × X) := ρ (chartAt (Vec d) p z.2)

omit [MeasurableSpace X] in
theorem wallTest_local (p : X) (ρ : Vec d → ℝ) (t : ℝ) :
    localField p (wallTest p ρ) =ᶠ[𝓝 (t,chartAt (Vec d) p p)]
      (fun a : ℝ × Vec d ↦ ρ a.2) := by
  let c := chartAt (Vec d) p
  have ht : ∀ᶠ z : ℝ × Vec d in 𝓝 (t,c p), z.2 ∈ c.target :=
    continuous_snd.continuousAt.eventually (c.open_target.mem_nhds (mem_chart_target _ _))
  filter_upwards [ht] with z hz
  exact congrArg ρ (c.right_inv hz)

theorem DefinesWall.test_max (hw : DefinesWall B p ρ) (t : ℝ)
    (hF : ∀ z ∈ F, z.2 ∈ B.D) : IsLocalMaxOn (wallTest p ρ) F (t,p) := by
  let c := chartAt (Vec d) p
  have hc : ContinuousAt (fun z : ℝ × X ↦ c z.2) (t,p) :=
    (c.continuousAt (mem_chart_source _ _)).comp continuous_snd.continuousAt
  have hsrc : ∀ᶠ z : ℝ × X in 𝓝 (t,p), z.2 ∈ c.source :=
    continuous_snd.continuousAt.eventually (c.open_source.mem_nhds (mem_chart_source _ _))
  have he : ∀ᶠ z : ℝ × X in 𝓝 (t,p), z.2 ∈ B.D → ρ (c z.2) ≤ 0 := by
    filter_upwards [hsrc,hc.eventually hw.2.2.2] with z hz hz'
    rw [← hz',c.left_inv hz]
    exact id
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with z hz hh
  exact (hh (hF z hz)).trans_eq hw.2.1.symm

theorem wallTest_deriv (hw : DefinesWall B p ρ) (t : ℝ) :
    fderiv ℝ (localField p (wallTest p ρ)) (t,chartAt (Vec d) p p) =
      (fderiv ℝ ρ (chartAt (Vec d) p p)).comp (ContinuousLinearMap.snd ℝ ℝ (Vec d)) := by
  rw [(wallTest_local p ρ t).fderiv_eq]
  exact ((hw.1.differentiable (by simp) _).hasFDerivAt.comp _
    hasFDerivAt_snd).fderiv

theorem wallTest_noncritical (hw : DefinesWall B p ρ) (t : ℝ) :
    fderiv ℝ (localField p (wallTest p ρ)) (t,chartAt (Vec d) p p) ≠ 0 := by
  intro h
  rw [wallTest_deriv hw] at h
  exact hw.2.2.1 (ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h (0,v))


section Space
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [MeasurableSpace X] in
theorem spatial_fderiv {f : Vec d → Y} (hf : Differentiable ℝ f) (z u : ℝ × Vec d) :
    fderiv ℝ (fun a : ℝ × Vec d ↦ f a.2) z u = fderiv ℝ f z.2 u.2 := by
  exact DFunLike.congr_fun (((hf _).hasFDerivAt.comp z hasFDerivAt_snd).fderiv) u

theorem spatial_hess (B : Body d X) (p : X) {f : Vec d → Y} (hf : ContDiff ℝ ∞ f)
    (z u v : ℝ × Vec d) :
    hess B p (fun a ↦ f a.2) z u v =
      fderiv ℝ (fun y ↦ fderiv ℝ f y v.2) z.2 u.2 -
      fderiv ℝ f z.2 (gamma B p z.2 u.2 v.2) := by
  have hd := hf.differentiable (by simp)
  have hd' : Differentiable ℝ (fun y ↦ fderiv ℝ f y v.2) := by
    exact ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).clm_apply
      (differentiable_const _)
  simp only [hess,spatial_fderiv hd]
  rw [spatial_fderiv hd']
end Space

theorem Witness.avoids_strict (hw : Witness B b H E F) (hF : ∀ z ∈ F, z.2 ∈ B.D)
    (ht : t ∈ Ioo (-b) b) (hne : (t,p) ∉ E) (hρ : DefinesWall B p ρ)
    (hk : WallCurvature B p true) : (t,p) ∉ F := by
  intro hz
  have hloc := wallTest_local p ρ t
  have hd : ContDiffAt ℝ 2 (localField p (wallTest p ρ)) (t,chartAt (Vec d) p p) :=
    ((hρ.1.comp contDiff_snd).contDiffAt.of_le (by simp)).congr_of_eventuallyEq hloc
  obtain ⟨v,hv,htan,hneg⟩ := hw.test _ hz ht (wallTest p ρ) hd
    (hρ.test_max t hF) (wallTest_noncritical hρ t) (fun h ↦ False.elim (hne h))
  have hv' : v ≠ 0 := by
    rintro rfl
    simp at hv
  change fderiv ℝ (localField p (wallTest p ρ)) (t,chartAt (Vec d) p p) (1,v) = 0 at htan
  rw [wallTest_deriv hρ] at htan
  have ht0 : fderiv ℝ ρ (chartAt (Vec d) p p) v = 0 := htan
  have hpos : 0 < hess B p (fun a ↦ ρ a.2) (0,chartAt (Vec d) p p) (0,v) (0,v) :=
    hk ρ hρ v hv' ht0
  change hess B p (localField p (wallTest p ρ)) (t,chartAt (Vec d) p p) (1,v) (1,v) ≤ 0 at hneg
  rw [hess_congr hloc] at hneg
  rw [spatial_hess _ _ hρ.1] at hneg hpos
  exact hpos.not_ge hneg

end RobustWave
