module

public import Solution.VolumeConnection

/-! Coordinate divergence formula for the scalar Laplace–Beltrami operator. Works up to the wall in the ambient chart. -/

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
variable {g h : Vec d → ℝ}

def chartGrad (B : Body d X) (p : X) (g : Vec d → ℝ) (y : Vec d) :=
  sharp B p y (fderiv ℝ g y)

def divCoord (F : Vec d → Vec d) (y : Vec d) := ∑ i, fderiv ℝ F y (axis i) i

def flux (B : Body d X) (p : X) (g : Vec d → ℝ) (y : Vec d) :=
  density B p y • chartGrad B p g y

theorem Admissible.grad_reg (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (chartGrad B p g) y := by
  have hf := hg.fderiv_right (m := ∞) (by simp)
  unfold chartGrad sharp
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
    ((hB.inverse_smooth hy i j).mul (hf.clm_apply contDiffAt_const)).smul contDiffAt_const

theorem Admissible.flux_reg (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (flux B p g) y :=
  (hB.density_smooth hy).smul (hB.grad_reg hy hg)

theorem Admissible.grad_diff (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g y) (v w : Vec d) :
    fderiv ℝ (fderiv ℝ g) y v w =
      fderiv ℝ (gForm B p) y v (chartGrad B p g y) w +
      gForm B p y (fderiv ℝ (chartGrad B p g) y v) w := by
  have he : (fun z ↦ fderiv ℝ g z w) =ᶠ[𝓝 y] fun z ↦ gForm B p z (chartGrad B p g z) w := by
    filter_upwards [(chartAt (Vec d) p).open_target.mem_nhds hy] with z hz
    exact (sharp_apply B hz (fderiv ℝ g z) w).symm
  have hf := ((hB.form_smooth hy).differentiableAt (by simp)).hasFDerivAt
  have hd := ((hB.grad_reg hy hg).differentiableAt (by simp)).hasFDerivAt
  have h := ((hf.clm_apply hd).clm_apply (hasFDerivAt_const w y)).congr_of_eventuallyEq he
  rw [← c2_second (hg.of_le (by simp)) v w,h.fderiv]
  simp only [ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,add_apply,
    ContinuousLinearMap.flip_apply]
  ring

theorem Admissible.grad_hess (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g y) (v w : Vec d) :
    spaceHess B p y g v w =
      gForm B p y (fderiv ℝ (chartGrad B p g) y v + gamma B p y v (chartGrad B p g y)) w := by
  rw [spaceHess,hB.grad_diff hy hg,hB.compatible hy,
    gForm_symm B p y (gamma B p y v w),map_add (gForm B p y),add_apply]
  rw [show gForm B p y (chartGrad B p g y) (gamma B p y v w) = _ from
    sharp_apply B hy (fderiv ℝ g y) (gamma B p y v w)]
  ring

theorem Admissible.lap_grad (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g y) :
    chartLap B p g y = divCoord (chartGrad B p g) y +
      ∑ i, gamma B p y (axis i) (chartGrad B p g y) i := by
  simp only [chartLap,metricTrace,hB.grad_hess hy hg,smul_eq_mul,contract_lower B hy,
    PiLp.add_apply,Finset.sum_add_distrib,divCoord]

theorem divCoord_smul {F : Vec d → Vec d}
    (hh : DifferentiableAt ℝ h y) (hF : DifferentiableAt ℝ F y) :
    divCoord (fun z ↦ h z • F z) y = h y * divCoord F y + fderiv ℝ h y (F y) := by
  unfold divCoord
  conv_rhs => rhs; rw [← sum_axis (F y)]
  rw [(hh.hasFDerivAt.fun_smul hF.hasFDerivAt).fderiv,Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

theorem Admissible.div_flux (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g y) :
    divCoord (flux B p g) y = density B p y * chartLap B p g y := by
  unfold flux
  rw [divCoord_smul ((hB.density_smooth hy).differentiableAt (by simp))
    ((hB.grad_reg hy hg).differentiableAt (by simp)),hB.density_gamma hy,hB.lap_grad hy hg]
  ring

theorem Admissible.div_weighted_flux (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g y) (hh : DifferentiableAt ℝ h y) :
    divCoord (fun z ↦ h z • flux B p g z) y =
      density B p y * (h y * chartLap B p g y + fderiv ℝ h y (chartGrad B p g y)) := by
  rw [divCoord_smul hh ((hB.flux_reg hy hg).differentiableAt (by simp)),hB.div_flux hy hg,
    flux,map_smul,smul_eq_mul]
  ring

end RobustWave
