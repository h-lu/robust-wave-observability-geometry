module

public import Solution.LevelPatch

/-! The interior and the edge in a straightened chart satisfy the exact two immersion hypotheses of the frozen measures. -/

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

def interiorSet := P.e.source ∩ half m
def edgeSet := (wallIn m) ⁻¹' P.e.source
def edge := P.ψ ∘ wallIn m

theorem interiorSet_open : IsOpen P.interiorSet := P.e.open_source.inter (half_open m)
theorem edgeSet_open : IsOpen P.edgeSet := P.e.open_source.preimage (wallIn m).continuous

theorem interior_image : P.ψ '' P.interiorSet = P.ψ.target ∩ interior B.D := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨P.to_patch hv.1,(P.inner_iff hv.1).mpr hv.2⟩
  · rintro ⟨hx,hx'⟩
    have h := P.ψ.map_target hx
    rw [P.src] at h
    refine ⟨_,⟨h,(P.inner_iff h).mp ?_⟩,P.ψ.right_inv hx⟩
    rwa [P.ψ.right_inv hx]

theorem edge_image (hB : Admissible B) :
    P.edge '' P.edgeSet = P.ψ.target ∩ frontier B.D := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨P.to_patch hv,(P.wall_iff hB hv).mpr (wallIn_zero _)⟩
  · rintro ⟨hx,hx'⟩
    have h := P.ψ.map_target hx
    rw [P.src] at h
    have hz := (P.wall_iff hB h).mp (by rwa [P.ψ.right_inv hx])
    let v : Vec m := WithLp.toLp 2 fun i ↦ P.ψ.symm x i.succ
    have he : wallIn m v = P.ψ.symm x := by
      ext i
      cases i using Fin.cases
      · rw [wallIn_zero,hz]
      · rw [wallIn_succ]
    refine ⟨v,?_,?_⟩
    · change wallIn m v ∈ P.e.source
      rwa [he]
    · rw [edge,Function.comp_apply,he,P.ψ.right_inv hx]

theorem coord_deriv (hy : y ∈ P.e.source) (v : V) :
    fderiv ℝ P.ρ (P.e y) (fderiv ℝ P.e y v) = -v 0 := by
  have he : P.ρ ∘ P.e =ᶠ[𝓝 y] fun z ↦ -z 0 :=
    (P.e.open_source.eventually_mem hy).mono (P.coord · ·)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  erw [fderiv_comp y (P.reg.differentiable (by simp) _) ((P.regE _ hy).differentiableAt (by simp)),
    (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt.neg.fderiv] at hd
  exact DFunLike.congr_fun hd v

theorem noncritical (hy : y ∈ P.e.source) : fderiv ℝ P.ρ (P.e y) ≠ 0 := by
  intro h
  simpa [h,axis] using P.coord_deriv hy (axis 0)


variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

theorem regψ (hy : y ∈ P.e.source) : ContMDiffAt Iₘ Iₘ ∞ P.ψ y :=
  (chart_inv_smooth (P.to_chart hy)).comp y (P.regE y hy).contMDiffAt

theorem regψ_inv {x} (hx : x ∈ P.ψ.target) : ContMDiffAt Iₘ Iₘ ∞ P.ψ.symm x :=
  (P.regS _ (P.chart_target hx)).contMDiffAt.comp x (chart_smooth (P.chart_source hx))

theorem immersion (hy : y ∈ P.e.source) : Function.Injective (mfderiv Iₘ Iₘ P.ψ y) :=
  ((P.differential.trans (mdifferentiable_chart P.p).symm).mfderiv_bijective
    (show y ∈ P.ψ.source from P.src.symm ▸ hy)).1

theorem volume_param : Param (d := m+1) (interior B.D) P.ψ P.interiorSet :=
  ⟨P.interiorSet_open,P.ψ.injOn.mono (by rw [P.src]; exact inter_subset_left),
    fun _ hy ↦ (P.inner_iff hy.1).mpr hy.2,
    fun _ hy ↦ (P.regψ hy.1).contMDiffWithinAt,fun _ hy ↦ P.immersion hy.1⟩

theorem edge_deriv (hw : w ∈ P.edgeSet) :
    mfderiv 𝓘(ℝ,Vec m) Iₘ P.edge w =
      (mfderiv Iₘ Iₘ P.ψ (wallIn m w)).comp
        (mfderiv 𝓘(ℝ,Vec m) Iₘ (wallIn m) w) :=
  mfderiv_comp w ((P.regψ hw).mdifferentiableAt (by simp))
    (wallIn m).differentiableAt.mdifferentiableAt

theorem edge_param (hB : Admissible B) : Param (d := m+1) (frontier B.D) P.edge P.edgeSet := by
  refine ⟨P.edgeSet_open,?_,fun _ hw ↦ (P.wall_iff hB hw).mpr (wallIn_zero _),?_,?_⟩
  · intro v hv w hw he
    exact wallIn_inj m (P.ψ.injOn (by rw [P.src]; exact hv) (by rw [P.src]; exact hw) he)
  · intro w hw
    exact ((P.regψ hw).comp w (wallIn m).contDiff.contDiffAt.contMDiffAt).contMDiffWithinAt
  · intro w hw
    rw [P.edge_deriv hw,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    exact (P.immersion hw).comp (wallIn_inj m)

end Patch

end RobustWave
