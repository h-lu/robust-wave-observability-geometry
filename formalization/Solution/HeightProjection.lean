module

public import Solution.FiberProjection

/-! A local projection to a regular level set with a quantitative estimate in the defining function. -/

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

namespace Divide
variable {d : ℕ} {H : Vec d → ℝ} {x : Vec d}

theorem Straight.projection (J : Straight H x) :
    ∃ (u : Vec d → Vec (d-1)) (v : Vec (d-1) → Vec d) (M : ℝ), Sm u ∧ Sm v ∧
      0 < M ∧ ∀ᶠ y in 𝓝 x, H (v (u y)) = 0 ∧ dist (v (u y)) y ≤ M * |H y| := by
  obtain ⟨u,v,hu,hv,he⟩ := J.fiber.parameters
  have hg : ContDiffAt ℝ 1 J.back (J.send x) := J.back_reg.contDiffAt.of_le (by simp)
  obtain ⟨K,S,hS,hK⟩ := hg.exists_lipschitzOnWith
  let q (z) := J.fiber.point (z,0)
  have hq : q (J.send x) = J.send x := J.fiber.stay J.base 0
  have ht := J.send_reg.continuous.tendsto x
  have ha : Tendsto (q ∘ J.send) (𝓝 x) (𝓝 (J.send x)) := by
    conv_rhs => rw [←hq]
    exact ((J.fiber.point_reg.continuous.comp (continuous_id.prodMk
      continuous_const)).tendsto _).comp ht
  have hb : Tendsto (J.back ∘ q ∘ J.send) (𝓝 x) (𝓝 x) := by
    have hh := (J.back_reg.continuous.tendsto _).comp ha
    rwa [J.left.self_of_nhds] at hh
  refine ⟨u ∘ J.send,J.back ∘ v,K*‖J.fiber.vec‖+1,hu.comp J.send_reg,
    J.back_reg.comp hv,by positivity,?_⟩
  filter_upwards [ht.eventually hS,ha.eventually hS,ha.eventually J.right,
    hb.eventually J.height,J.left,J.height] with y hy hz hj hh hl hs
  simp only [Function.comp_apply,he]
  constructor
  · exact hh.symm.trans ((congrArg J.fiber.height hj).trans (J.fiber.at_zero _))
  have hd := hK.dist_le_mul _ hz _ hy
  dsimp only [Function.comp_apply,q] at hd
  rw [hl,J.fiber.distance,hs] at hd
  apply hd.trans
  linarith only [abs_nonneg (H y)]

end Divide

end Rays

end RobustWave
