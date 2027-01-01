module

public import Solution.WallStraightening

/-! The smooth division operation agrees with the original function after multiplication, on a uniform neighborhood. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Divide

open Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v u : E} {s : ℝ} {F : E × ℝ → ℝ} {f g : E → ℝ}
    {m n : ℕ} {l : E →L[ℝ] ℝ}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞


namespace Straight
variable (J : Straight f x)

def landing (y : E) := J.fiber.point (J.send y,0)
def foot (y : E) := J.back (J.landing y)
def divide (g : E → ℝ) := J.fiber.quotient (g ∘ J.back) ∘ J.send

theorem reg (hg : Sm g) : Sm (J.divide g) :=
  (J.fiber.quotient_reg (hg.comp J.back_reg)).comp J.send_reg

theorem landing_base : J.landing x = J.send x := J.fiber.stay J.base 0
theorem foot_base : J.foot x = x := by rw [foot,J.landing_base,J.left.self_of_nhds]

theorem landing_tend : Tendsto J.landing (𝓝 x) (𝓝 (J.send x)) := by
  rw [←J.landing_base]
  exact (J.fiber.point_reg.continuous.comp
    (J.send_reg.continuous.prodMk continuous_const)).tendsto _

theorem foot_tend : Tendsto J.foot (𝓝 x) (𝓝 x) := by
  have h := (J.back_reg.continuous.tendsto _).comp J.landing_tend
  rwa [J.left.self_of_nhds] at h

theorem vanishes : ∀ᶠ y in 𝓝 x, f (J.foot y) = 0 := by
  filter_upwards [J.foot_tend.eventually J.height,J.landing_tend.eventually J.right] with y ha hb
  rw [←ha,foot,hb]
  exact J.fiber.at_zero _

theorem restore : ∀ᶠ y in 𝓝 x, ∀ g : E → ℝ, Sm g →
    f y * J.divide g y = g y - g (J.foot y) := by
  filter_upwards [J.left,J.height] with y hl hh g hg
  rw [←hh,divide,Function.comp_apply,J.fiber.fundamental (hg.comp J.back_reg),
    Function.comp_apply,hl]
  rfl

theorem uniform {U : Set E} (hU : U ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, ∀ g : E → ℝ, Sm g →
    (∀ a ∈ U, f a = 0 → g a = 0) → f y * J.divide g y = g y := by
  filter_upwards [J.restore,J.foot_tend.eventually hU,J.vanishes] with y hr hu hv g hg he
  rw [hr g hg,he _ hu hv,sub_zero]
end Straight

structure Method (f : E → ℝ) (x : E) where
  apply : (E → ℝ) → E → ℝ
  rule : (∃ J : Straight f x, apply = J.divide) ∨
    (∃ a : E → ℝ, Sm a ∧ apply = fun g ↦ a*g)
  divide : ∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, ∀ g : E → ℝ, Sm g →
    (∀ a ∈ U, f a = 0 → g a = 0) → f y * apply g y = g y

theorem Method.reg (M : Method f x) (hg : Sm g) : Sm (M.apply g) := by
  rcases M.rule with ⟨J,he⟩|⟨a,ha,he⟩
  · rw [he]; exact J.reg hg
  rw [he]; exact ha.mul hg

theorem method_exists [FiniteDimensional ℝ E] (hf : Sm f)
    (h : f x = 0 → ∃ v, fderiv ℝ f x v = 1) : Nonempty (Method f x) := by
  by_cases hx : f x = 0
  · obtain ⟨v,hv⟩ := h hx
    obtain ⟨J⟩ := straight hf hx hv
    exact ⟨J.divide,Or.inl ⟨J,rfl⟩,fun _ hU ↦ J.uniform hU⟩
  have hn := hf.continuous.continuousAt.eventually_ne hx
  obtain ⟨a,ha,he⟩ := Waves.extend_germ (f:=f⁻¹) (hn.mono fun _ hy ↦ hf.contDiffAt.inv hy)
  refine ⟨fun g ↦ a*g,Or.inr ⟨a,ha,rfl⟩,fun U _ ↦ ?_⟩
  filter_upwards [hn,he] with y hy h g _ _
  rw [Pi.mul_apply,h,Pi.inv_apply,mul_inv_cancel_left₀ hy]

end Rays.Divide

end RobustWave
