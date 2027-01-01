module

public import Solution.RayPairing

/-! Recover a variable slice point and signed ray length in the fixed ambient coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

variable {a a₀ c : Phase d} {z : View d} {ρ : Vec d → ℝ}
open scoped Classical
variable {l : Vec d →L[ℝ] ℝ} {σ : ℝ}

namespace Optics
variable {ξ : Vec d} {u₀ : Vec d}
namespace Lens
variable (L : Lens B p x v ρ σ) {b : BundleRay d} {j : Lane d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include L hB


omit L hB [IsManifold (Iₑ d) ∞ X] in
theorem normal_embed :
    Tendsto (fun a : Phase d ↦ (a.1,a.2,(0:ℝ))) (𝓝 (v,x)) (𝓝 (v,x,(0:ℝ))) :=
  continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_const)

def root (a : Phase d) := L.read (a.1,a.2,0)
def info (a : Phase d) := (a.1,L.root a)
def velocity (a : Phase d) := L.speed (L.info a)
def spatial (a : Phase d) := label B p x a.1 (L.root a).1 + (L.root a).2

theorem info_zero : L.info (v,x) = (v,x,0) := Prod.ext rfl (L.read_zero hB)

theorem root_near :
    ∀ᶠ a in 𝓝 (v,x), SmAt L.root a ∧ L.pos (L.info a) = a.2 ∧ ρ (L.root a).1 = 0 := by
  filter_upwards [normal_embed.eventually (L.right hB)] with a ha
  refine ⟨ha.1.comp a (f:=fun a : Phase d ↦ (a.1,a.2,(0:ℝ)))
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)),?_⟩
  exact Prod.mk.inj ha.2

theorem info_tends :
    Tendsto L.info (𝓝 (v,x)) (𝓝 (v,x,(0:ℝ))) := by
  rw [←L.info_zero hB]
  exact continuousAt_fst.prodMk_nhds (L.root_near hB).self_of_nhds.1.continuousAt

theorem regular :
    ∀ᶠ a in 𝓝 (v,x), SmAt L.spatial a ∧ SmAt L.velocity a ∧
      gForm B p a.2 (L.velocity a) (L.velocity a) = 1 := by
  filter_upwards [L.root_near hB,continuousAt_fst.eventually_ne L.ok.nonzero,
    (L.info_tends hB).eventually (L.emit_near hB),
    (L.info_tends hB).eventually (L.unit hB)] with a hr hn he hu
  have hh := (label_smooth B L.ok.center hn).comp a (f:=Prod.fst) contDiffAt_fst
  have ht : SmAt L.info a := contDiffAt_fst.prodMk hr.1
  rw [hr.2.1] at hu
  exact ⟨(hh.clm_apply hr.1.fst).add hr.1.snd,
    L.A.vel_reg.contDiffAt.comp a (he.comp a ht),hu⟩

theorem wall :
    ∀ᶠ a in 𝓝 (v,x), ρ a.2 = 0 →
      L.spatial a = label B p x a.1 a.2 ∧ L.velocity a = start B p x ρ σ a ∧
      L.root a = (a.2,0) := by
  filter_upwards [L.slice hB] with a ha h
  have he : L.root a = (a.2,0) := ha h
  simp only [spatial,velocity,info,he,add_zero,L.speed_zero,Prod.mk.eta,and_self]

theorem root_df :
    ∀ᶠ a in 𝓝 (v,x), ∀ u : Vec d, let j := fderiv ℝ L.root a (0,u);       fderiv ℝ L.pos (L.info a) (0,j) = u ∧ fderiv ℝ ρ (L.root a).1 j.1 = 0 := by
  filter_upwards [(L.root_near hB).eventually_nhds,
    (L.info_tends hB).eventually (L.emit_near hB)] with a ha he
  intro u
  have h₁ : L.pos ∘ L.info =ᶠ[𝓝 a] Prod.snd := ha.mono fun _ h ↦ h.2.1
  have h₂ : ρ ∘ (fun y ↦ (L.root y).1) =ᶠ[𝓝 a] 0 := ha.mono fun _ h ↦ h.2.2
  have hd := (ha.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt L.info _ a := (hasFDerivAt_id (𝕜:=ℝ) a).fst.prodMk hd
  have hp : DifferentiableAt ℝ L.pos (L.info a) :=
    (L.A.pos_reg.differentiable (by simp) _).comp _ (he.differentiableAt (by simp))
  have hh := (hp.hasFDerivAt.comp a hi).congr_of_eventuallyEq h₁.symm
  have hu := ((L.ok.smooth.differentiable (by simp) _).hasFDerivAt.comp a hd.fst).congr_of_eventuallyEq
    h₂.symm
  exact ⟨DFunLike.congr_fun (hh.unique (hasFDerivAt_id (𝕜:=ℝ) a).snd) (0,u),
    DFunLike.congr_fun (hu.unique (hasFDerivAt_const (0:ℝ) a)) (0,u)⟩

end Lens

end Optics

end Rays

end RobustWave
