module

public import Solution.ModerateFamily

/-! Use a regular defining function as a straight transverse coordinate with two smooth ambient maps. -/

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


variable [FiniteDimensional ℝ E]

structure Straight (f : E → ℝ) (x : E) where
  fiber : Fiber E
  send : E → E
  back : E → E
  send_reg : Sm send
  back_reg : Sm back
  base : fiber.height (send x) = 0
  height : ∀ᶠ y in 𝓝 x, fiber.height (send y) = f y
  left : ∀ᶠ y in 𝓝 x, back (send y) = y
  right : ∀ᶠ u in 𝓝 (send x), send (back u) = u

theorem straight (hf : Sm f) (hx : f x = 0) (hv : fderiv ℝ f x v = 1) :
    Nonempty (Straight f x) := by
  let J : Fiber E := ⟨fderiv ℝ f x,x,v,hv⟩
  let b := fun y ↦ y + (f y-J.height y) • v
  have h : Sm b := contDiff_id.add ((hf.sub J.height_reg).smul contDiff_const)
  have ha : HasFDerivAt J.height (fderiv ℝ f x) x := by
    have he : J.height = fun y ↦ J.linear y - J.linear x := by ext; simp [Fiber.height,J]
    rw [he]
    exact J.linear.hasFDerivAt.sub_const _
  have hd : fderiv ℝ b x = ContinuousLinearMap.id ℝ E := by
    have hh := (hasFDerivAt_id (𝕜:=ℝ) x).add
      ((((hf.differentiable (by simp) x).hasFDerivAt).sub ha).smul_const v)
    rw [show fderiv ℝ b x = _ from hh.fderiv]
    ext y
    simp
  obtain ⟨g,hg⟩ := inverse (f:=b) (a:=x) (Eventually.of_forall fun _ ↦ h.contDiffAt)
    (by rw [hd]; exact Function.bijective_id)
  obtain ⟨G,hG,he⟩ := Waves.extend_germ (f:=g) (hg.1.mono fun _ hh ↦ hh.1)
  have hc (y : E) : J.height (b y) = f y := by
    simp only [b,Fiber.height,map_sub,map_add,map_smul,smul_eq_mul,
      show J.linear v = 1 from hv]
    ring
  refine ⟨J,b,G,h,hG,(hc _).trans hx,Eventually.of_forall hc,?_,?_⟩
  · filter_upwards [hg.2,(h.continuous.tendsto x).eventually he] with y hy he'
    exact he'.trans hy
  filter_upwards [hg.1,he] with u hu hu'
  exact (congrArg b hu').trans hu.2

end Rays.Divide

end RobustWave
