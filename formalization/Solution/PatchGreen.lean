module

public import Solution.ScalarGrad
public import Solution.FinitePartition

/-! Green's formula for a multiplier supported in one straightened patch. Neither smooth function has to vanish on the wall. -/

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

variable {z : Vec (m+1)} {a g : X → ℝ}

omit [IsManifold Iₘ ∞ X] in
theorem noncritical_target (hz : z ∈ P.e.target) : fderiv ℝ P.ρ z ≠ 0 := by
  simpa [P.e.right_inv hz] using P.noncritical (P.e.map_target hz)

omit [IsManifold Iₘ ∞ X] in
theorem zero_on_wall (hB : Admissible B) (hz : z ∈ P.e.target) (h : P.ρ z = 0) :
    P.c.symm z ∈ frontier B.D := by
  have he := P.e.map_target hz
  have hc := P.coord _ he
  have hw := P.wall_iff hB he
  rw [P.e.right_inv hz,h] at hc
  rw [ψ,OpenPartialHomeomorph.trans_apply,P.e.right_inv hz] at hw
  exact hw.mpr (neg_eq_zero.mp hc.symm)

theorem normal_eq (hB : Admissible B) (hz : z ∈ P.e.target) (h : P.ρ z = 0)
    (hg : ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ g) :
    normalD B g (P.c.symm z) =
      fderiv ℝ (g ∘ P.c.symm) z (unitOut B P.p P.ρ z) := by
  have hh := P.target hz
  have he := hB.normalD_chart (P.zero_on_wall hB hz h) (P.c.map_target hh)
    (P.reg.differentiable (by simp) _) (by rw [P.c.right_inv hh]; exact P.noncritical_target hz)
    (by rwa [P.c.right_inv hh]) (by rw [P.c.right_inv hh]; exact (P.e.open_target.eventually_mem hz).mono (P.level · ·))
    (hg _)
  rwa [P.c.right_inv hh] at he

theorem conormal_flux (hB : Admissible B) (hg : ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ g)
    (a : X → ℝ) (hz : z ∈ P.e.target) (h : P.ρ z = 0) :
    fderiv ℝ P.ρ z (a (P.c.symm z) • flux B P.p (g ∘ P.c.symm) z) =
      density B P.p z * normalScale B P.p P.ρ z * (a (P.c.symm z) * normalD B g (P.c.symm z)) := by
  have hs := (normalScale_pos B (P.target hz) (P.noncritical_target hz)).ne'
  rw [P.normal_eq hB hz h hg,unitOut,flux,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,chartGrad,chartGrad,dual_symm B (P.target hz)]
  field_simp

theorem green_local [T2Space X] [BorelSpace X] (hB : Admissible B)
    (ha : ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ a) (hg : ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ g)
    (hc : HasCompactSupport a) (hs : tsupport a ⊆ P.ψ.target) :
    ∫ x, greenTerm B a g x ∂B.vol = ∫ x, a x * normalD B g x ∂B.area := by
  let Y := fun z ↦ a (P.c.symm z) • flux B P.p (g ∘ P.c.symm) z
  have hY : P.Supported Y := by
    refine ⟨tsupport a,hc,hs,?_⟩
    intro z _ hz
    simp [Y,(notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds]
  refine P.stokes hB hY ?_ (hB.greenTerm_cont ha hg).continuousOn
    (fun _ hx ↦ greenTerm_off B (mt (@hs _) hx) g)
    (ha.continuous.continuousOn.mul (hB.normalD_continuous hg)) ?_ ?_
    (fun _ hz h ↦ P.conormal_flux hB hg a hz h)
  · intro z hz
    exact (field_reg (P.target hz) (ha _)).smul
      (hB.flux_reg (P.target hz) (field_reg (P.target hz) (hg _)))
  · intro x hx
    simp [(notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)).eq_of_nhds]
  · intro z hz
    rw [hB.greenTerm_chart (P.target hz) ha hg]
    exact hB.div_weighted_flux (P.target hz) (field_reg (P.target hz) (hg _))
      ((field_reg (P.target hz) (ha _)).differentiableAt (by simp))

end Patch

end RobustWave
