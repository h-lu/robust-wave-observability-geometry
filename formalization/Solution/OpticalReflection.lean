module

public import Solution.OpticalTrack

/-! Real waves launched from either side of one slice have exactly the same trace, independently of the two truncation orders. -/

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


theorem Fit.trace :
    ∀ᶠ a in 𝓝 (v,x), ρ a.2 = 0 → ∀ t : ℝ,
      T.back (a.1,t,a.2) = (t,a.2) ∧ T.span (a.1,t,a.2) = 0 ∧
      T.phase (a.1,t,a.2) = label B p x a.1 a.2 - t := by
  filter_upwards [H.read,L.wall hB] with a ha hw hr t
  obtain ⟨he,_,hh⟩ := hw hr
  simpa only [he,hh,sub_zero] using ha t

theorem Fit.wave_trace :
    ∀ᶠ a in 𝓝 (v,x), ρ a.2 = 0 → ∀ (t : ℝ) (D : Beam d), D.ξ = a.1 →
      D.wave T (t,a.2) = Tube.cut (D.K • ((t,a.2) - D.center)) *
        Real.cos (D.freq * (label B p x a.1 a.2 - t) + D.shift) := by
  filter_upwards [H.trace hB] with a ha hr t D hd
  obtain ⟨he,hh,hf⟩ := ha hr t
  rw [Beam.wave,hd,T.field_trace hh,he,Tube.phi,hf,Beam.knobs,inv_inv]

theorem Fit.reflection {τ : ℝ} {M : Lens B p x v ρ τ} {S : Tube d} (J : Fit M S) :
    ∀ᶠ a in 𝓝 (v,x), ρ a.2 = 0 → ∀ (t : ℝ) (D : Beam d), D.ξ = a.1 →
      (D.wave T - D.wave S) (t,a.2) = 0 := by
  filter_upwards [H.wave_trace hB,J.wave_trace hB] with a ha hj hr t D hd
  rw [Pi.sub_apply,ha hr t D hd,hj hr t D hd,sub_self]
end Optics

end Rays

end RobustWave
