module

public import Solution.PatchFlux

/-! Transfer support through a chart and extend by zero. Compactness keeps the extension smooth even at the artificial edges of the patch. -/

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

variable {Y : Vec (m+1) → Vec (m+1)}

def localFlux (Y : V → V) := P.e.source.indicator (P.transport Y)

def Supported (Y : V → V) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ P.ψ.target ∧
    ∀ z ∈ P.e.target, P.c.symm z ∉ K → Y z = 0

theorem support_flux (hY : P.Supported Y) :
    ∃ L, IsCompact L ∧ L ⊆ P.e.source ∧ Function.support (P.localFlux Y) ⊆ L := by
  obtain ⟨K,hk,hs,he⟩ := hY
  refine ⟨P.ψ.symm '' K,hk.image_of_continuousOn (P.ψ.continuousOn_symm.mono hs),?_,?_⟩
  · rw [← P.src]
    exact image_subset_iff.mpr fun _ hx ↦ P.ψ.map_target (hs hx)
  intro v hv
  have h : v ∈ P.e.source := by
    by_contra hn
    exact hv (indicator_of_notMem hn _)
  refine ⟨P.ψ v,?_,P.ψ.left_inv (P.src.symm ▸ h)⟩
  by_contra hn
  apply hv
  rw [localFlux,indicator_of_mem h]
  exact P.transport_zero (he _ (P.e.map_source h) hn)

theorem compact_flux (hY : P.Supported Y) : HasCompactSupport (P.localFlux Y) := by
  obtain ⟨L,hl,_,hs⟩ := P.support_flux hY
  exact HasCompactSupport.of_support_subset_isCompact hl hs

theorem flux_outside (hY : P.Supported Y) (hy : y ∉ P.e.source) :
    P.localFlux Y =ᶠ[𝓝 y] (0 : V → V) := by
  obtain ⟨L,hl,hs,he⟩ := P.support_flux hY
  exact notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hy (hs (closure_minimal he hl.isClosed h))

theorem flux_inside (hy : y ∈ P.e.source) :
    P.localFlux Y =ᶠ[𝓝 y] P.transport Y :=
  (P.e.open_source.eventually_mem hy).mono fun _ h ↦ indicator_of_mem h _

theorem div_outside (hY : P.Supported Y) (hy : y ∉ P.e.source) :
    divCoord (P.localFlux Y) y = 0 := by
  simp [divCoord,(P.flux_outside hY hy).fderiv_eq]


variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

theorem reg_localFlux (hY : P.Supported Y) (hr : ∀ z ∈ P.e.target, ContDiffAt ℝ ∞ Y z) :
    ContDiff ℝ ∞ (P.localFlux Y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ P.e.source
  · exact (P.transport_reg hz (hr _ (P.e.map_source hz))).congr_of_eventuallyEq (P.flux_inside hz)
  · exact contDiffAt_const.congr_of_eventuallyEq (P.flux_outside hY hz)

theorem div_inside (hr : ∀ z ∈ P.e.target, ContDiffAt ℝ ∞ Y z) (hy : y ∈ P.e.source) :
    divCoord (P.localFlux Y) y = |(jacRows P.e y).det| * divCoord Y (P.e y) := by
  rw [← P.div_transport hy (hr _ (P.e.map_source hy))]
  simp only [divCoord,(P.flux_inside hy (Y := Y)).fderiv_eq]

end Patch

end RobustWave
