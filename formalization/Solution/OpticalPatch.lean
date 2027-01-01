module

public import Solution.TubePatch

/-! Every optical launch gives a smooth local parametrix for the physical mass family. -/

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


open Lorentz.Repair
variable [IsManifold (Iₑ d) ∞ X]

structure Ready (L : Lens B p x v ρ σ) (T : Tube d) (A : MassLaw d X) (t : ℝ)
    : Prop extends Fit L T where
  rep : ∀ᶠ w in 𝓝 (v,t,x), Represents B p A T w.1 w.2

theorem Lens.ready (L : Lens B p x v ρ σ) (hB : Admissible B)
    (A : MassLaw d X) (t : ℝ) : ∃ T : Tube d, Ready L T A t := by
  obtain ⟨P,hp⟩ := operator_exists hB L.ok.center
  obtain ⟨V,hv,he⟩ := A.chart (z:=(t,x)) L.ok.center
  obtain ⟨T,ht,hu,h⟩ := L.fit hB P hv
  have hs : Tendsto (fun a : Base d ↦ (a.1,a.2.2)) (𝓝 (v,t,x)) (𝓝 (v,x)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  have hd : Tendsto Prod.snd (𝓝 (v,t,x)) (𝓝 (t,x)) := continuousAt_snd
  refine ⟨T,h,?_⟩
  filter_upwards [hs.eventually (h.good hB),hd.eventually he,
    hd.eventually (target_near (z:=(t,x)) L.ok.center),
    continuousAt_snd.snd.eventually hp] with a ha hb hc ho
  have hm : Matches T.op B p a.2 := ht.symm ▸ ho a.2.1
  exact ⟨hc,hm,by rwa [hu],_,ha a.2.1 hm⟩
end Optics

end Rays

end RobustWave
