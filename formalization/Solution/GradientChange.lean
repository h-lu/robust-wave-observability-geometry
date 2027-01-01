module

public import Solution.Coefficients

/-! Identification of the transformed Dirichlet form with the geometric one. Both arguments are arbitrary smooth real functions in the patch. -/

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

namespace Patch
variable (P : Patch B) {y : Vec (m+1)} {w : Vec m}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti.PDE
open scoped Matrix
variable {a g : X → ℝ} {z : Vec (m+1)}

theorem coord_reg (hy : y ∈ P.e.source) (ha : ContMDiffAt Iₘ 𝓘(ℝ,ℝ) ∞ a (P.ψ y)) :
    ContDiffAt ℝ ∞ (a ∘ P.ψ) y :=
  contMDiffAt_iff_contDiffAt.mp (ha.comp y (P.regψ hy))

theorem pullCov_gradient (hy : y ∈ P.e.source) (ha : ContMDiffAt Iₘ 𝓘(ℝ,ℝ) ∞ a (P.ψ y)) :
    P.pullCov y (gradient (a ∘ P.ψ) y) = fderiv ℝ (a ∘ P.c.symm) (P.e y) := by
  have ht := P.e.map_source hy
  have h : (a ∘ P.ψ) ∘ P.e.symm =ᶠ[𝓝 (P.e y)] (a ∘ P.c.symm) := by
    filter_upwards [P.e.open_target.mem_nhds ht] with z hz
    change a (P.c.symm (P.e (P.e.symm z))) = a (P.c.symm z)
    rw [P.e.right_inv hz]
  have hr : DifferentiableAt ℝ (a ∘ P.ψ) (P.e.symm (P.e y)) := by
    rw [P.e.left_inv hy]
    exact (P.coord_reg hy ha).differentiableAt (by simp)
  rw [← h.fderiv_eq,fderiv_comp _ hr ((P.regS _ ht).differentiableAt (by simp)),P.e.left_inv hy]
  ext v
  simp only [pullCov,ContinuousLinearMap.comp_apply,innerSL_apply_apply,gradient,
    InnerProductSpace.toDual_symm_apply]

theorem coeff_gradient (hy : y ∈ P.e.source) (ha : ContMDiffAt Iₘ 𝓘(ℝ,ℝ) ∞ a (P.ψ y))
    (hg : ContMDiffAt Iₘ 𝓘(ℝ,ℝ) ∞ g (P.ψ y)) :
    matrixBilinearForm (P.coeff y) (gradient (a ∘ P.ψ) y) (gradient (g ∘ P.ψ) y) =
      areaFactor B P.ψ y * gradDot B a g (P.ψ y) := by
  rw [P.coeff_apply hy,P.pullCov_gradient hy ha,P.pullCov_gradient hy hg,
    gradDot_chart B (P.chart_source (P.to_patch hy)) ha hg]
  have he : P.c (P.ψ y) = P.e y := P.c.right_inv (P.to_chart hy)
  rw [he]
  rfl
end Patch

end RobustWave
