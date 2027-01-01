module

public import Solution.OpticalTube

/-! The spacetime phase is characteristic. Its Hamilton direction is the signed geodesic velocity. -/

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
open Waves Layer
variable {L : Lens B p x v ρ σ} {T : Tube d} {P : Operator d}
    {V : Knobs × Site d → ℝ} {b : BundleRay d} {j : Lane d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (H : Fit L T)
include hB H


theorem Fit.phase_df :
    ∀ᶠ a in 𝓝 (v,x), ∀ (t : ℝ) (u : Site d),
      δ u (T.phi a.1) (t,a.2) = fderiv ℝ (L.phase a.1) a.2 u.2 - u.1 := by
  filter_upwards [H.read.eventually_nhds,L.eikonal hB] with a hh ha t u
  have ht : Tendsto (fun z : Site d ↦ (a.1,z.2)) (𝓝 (t,a.2)) (𝓝 a) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto
  have he : T.phi a.1 =ᶠ[𝓝 (t,a.2)] (fun z ↦ L.phase a.1 z.2 - z.1) :=
    (ht.eventually hh).mono fun z hz ↦ (hz z.1).2.2
  have hid := hasFDerivAt_id (𝕜:=ℝ) (t,a.2)
  have hd := ((ha.1.differentiableAt (by simp)).hasFDerivAt.comp (t,a.2)
    hid.snd).sub hid.fst
  rw [δ,he.fderiv_eq,show fderiv ℝ (fun z : Site d ↦ L.phase a.1 z.2 - z.1) (t,a.2) = _
    from hd.fderiv]
  rfl

theorem Fit.principal :
    ∀ᶠ a in 𝓝 (v,x), ∀ t : ℝ, Matches T.op B p (t,a.2) →
      T.op.form (T.phi a.1) (T.phi a.1) (t,a.2) = 0 ∧
      ∀ f, T.op.form (T.phi a.1) f (t,a.2) = δ (1,L.velocity a) f (t,a.2) := by
  filter_upwards [H.phase_df hB,L.eikonal hB] with a hd he t hm
  refine ⟨hm.null (hd t) ?_,fun f ↦ ?_⟩
  · rw [he.2.1,he.2.2]
  rw [hm.light (hd t),he.2.1]

theorem Fit.symbol :
    ∀ᶠ a in 𝓝 (v,x), ∀ (t : ℝ) (u : Site d), δ u (T.phi a.1) (t,a.2) =
      gForm B p a.2 (L.velocity a) u.2 - u.1 := by
  filter_upwards [H.phase_df hB,L.spatial_df hB] with a hd he t u
  rw [hd,he]
end Optics

end Rays

end RobustWave
