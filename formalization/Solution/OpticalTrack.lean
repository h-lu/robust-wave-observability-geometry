module

public import Solution.OpticalSymbol

/-! The actual spacetime trajectories recover the same trace point on a neighborhood of every endpoint. -/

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


theorem Fit.travel :
    ∀ᶠ b in 𝓝 (v,x,(0:ℝ)), ρ b.2.1 = 0 → ∀ t : ℝ,
      T.flow ((b.1,t,b.2.1),b.2.2) = (t+b.2.2,L.pos b) ∧
      T.back (b.1,t+b.2.2,L.pos b) = (t,b.2.1) ∧ T.span (b.1,t+b.2.2,L.pos b) = b.2.2 := by
  have hp : Tendsto L.pos (𝓝 (v,x,(0:ℝ))) (𝓝 x) := by
    simpa using! (L.beam_near hB).self_of_nhds.fst.continuousAt.tendsto
  have hh : Tendsto (fun b : BundleRay d ↦ (b.1,L.pos b)) (𝓝 (v,x,(0:ℝ))) (𝓝 (v,x)) :=
    continuousAt_fst.tendsto.prodMk_nhds hp
  filter_upwards [H.walk,L.follow hB,hh.eventually H.read] with b hw hf hr hb t
  refine ⟨hw t,?_⟩
  have he := (hf hb).1
  have ha := hr (t+b.2.2)
  simpa only [he,add_sub_cancel_right] using And.intro ha.1 ha.2.1

theorem Fit.along :
    ∀ᶠ a in 𝓝 (v,x), ∀ t : ℝ, ∀ᶠ s in 𝓝 (L.root a).2,
      T.ray a.1 (t,a.2) s = (t-(L.root a).2+s,L.pos (a.1,(L.root a).1,s)) ∧
      T.back (a.1,T.ray a.1 (t,a.2) s) = T.back (a.1,t,a.2) ∧
      T.span (a.1,T.ray a.1 (t,a.2) s) = s := by
  filter_upwards [H.read,L.root_near hB,(L.info_tends hB).eventually
    (H.travel hB).eventually_nhds] with a ha hr ht t
  have hh : Tendsto (fun s ↦ (a.1,(L.root a).1,s)) (𝓝 (L.root a).2) (𝓝 (L.info a)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [hh.eventually ht] with s hs
  have he := hs hr.2.2 (t-(L.root a).2)
  unfold Tube.ray Tube.exitMap
  rw [(ha t).1,he.1]
  exact ⟨rfl,he.2⟩

theorem Fit.good :
    ∀ᶠ a in 𝓝 (v,x), ∀ t : ℝ, Matches T.op B p (t,a.2) →
      T.Good a.1 (t,a.2) (1,L.velocity a) := by
  filter_upwards [H.principal hB,H.along hB,H.read,L.root_near hB,
    (L.info_tends hB).eventually (L.travel hB)] with a hp ha hr hx hv t hm
  refine ⟨(hp t hm).1,(hp t hm).2,?_,?_,?_⟩
  · rw [(hr t).2.1,(ha t).self_of_nhds.1,sub_add_cancel]
    exact Prod.ext rfl hx.2.1
  · rw [(hr t).2.1]
    exact (((hasDerivAt_id' _).const_add (t-(L.root a).2)).prodMk hv.1).congr_of_eventuallyEq
      ((ha t).mono fun _ hy ↦ hy.1)
  · rw [(hr t).2.1]
    exact (ha t).mono fun _ hy ↦ hy.2
end Optics

end Rays

end RobustWave
