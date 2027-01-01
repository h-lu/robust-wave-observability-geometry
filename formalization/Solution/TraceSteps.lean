module

public import Solution.TraceDistances

/-! Endpoint distance to the launch point is bounded by a constant times absolute travel. -/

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

open Waves Layer
namespace Optics
variable {z : Site d} {ρ : Vec d → ℝ} {σ : ℝ} {L : Lens B p z.2 v ρ σ} {T : Tube d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (H : Fit L T)
include hB H

theorem Fit.step : ∃ K > (0:ℝ), ∀ᶠ b in 𝓝 (v,z), ‖b.2-T.back b‖ ≤ K*|T.span b| := by
  obtain ⟨K,U,hU,hK⟩ := (T.flow_reg.contDiffAt.of_le (m:=1) (by simp)
    (x:=((v,z),(0:ℝ)))).exists_lipschitzOnWith
  have hh := H.tends hB
  have ht := hh.fst_nhds.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ)))
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hh.eventually hU,ht.eventually hU,hh.fst_nhds.eventually H.initial,
    H.reset hB] with b h₁ h₂ h₃ h₄
  have he := hK.norm_sub_le h₁ h₂
  rw [h₄.1,h₃] at he
  have hn : ‖T.tracePoint b-((T.tracePoint b).1,0)‖ = |T.span b| := by
    simp [Tube.tracePoint,Prod.norm_def]
  rw [hn] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end Optics

end Rays

end RobustWave
