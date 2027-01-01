module

public import Solution.AverageDerivative

/-! The linear transverse homotopy, the division identity, and its weighted moments. -/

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


structure Fiber (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  linear : E →L[ℝ] ℝ
  origin : E
  vec : E
  dual : linear vec = 1

namespace Fiber
variable (J : Fiber E)

def height (x : E) := J.linear (x-J.origin)
def point (b : E × ℝ) := b.1 + ((b.2-1) * J.height b.1) • J.vec
def layer (m : ℕ) (f : E → ℝ) (b : E × ℝ) := (b.2-1)^m * f (J.point b)
def mean (m : ℕ) (f : E → ℝ) := av (J.layer m f)
def quotient (f : E → ℝ) := J.mean 0 (δ J.vec f)

theorem height_reg : Sm J.height := J.linear.contDiff.comp (contDiff_id.sub contDiff_const)
theorem point_reg : Sm J.point :=
  contDiff_fst.add ((((contDiff_snd.sub contDiff_const).mul
    (J.height_reg.comp contDiff_fst))).smul contDiff_const)
theorem layer_reg (hf : Sm f) (m : ℕ) : Sm (J.layer m f) :=
  ((contDiff_snd.sub contDiff_const).pow _).mul (hf.comp J.point_reg)
theorem mean_reg (hf : Sm f) (m : ℕ) : Sm (J.mean m f) := av_reg (J.layer_reg hf _)
theorem quotient_reg (hf : Sm f) : Sm (J.quotient f) := J.mean_reg (δ_reg hf _) _

theorem at_one (x : E) : J.point (x,1) = x := by simp [point]
theorem at_zero (x : E) : J.height (J.point (x,0)) = 0 := by
  simp only [point,height,map_sub,map_add,map_smul,smul_eq_mul,J.dual]
  ring

theorem stay (hx : J.height x = 0) (s : ℝ) : J.point (x,s) = x := by simp [point,hx]

theorem transverse (x : E) (s : ℝ) :
    HasDerivAt (fun t ↦ J.point (x,t)) (J.height x • J.vec) s := by
  simpa [point] using
    ((((hasDerivAt_id' s).sub_const 1).mul_const (J.height x)).smul_const J.vec).const_add x

theorem fundamental (hf : Sm f) (x : E) :
    J.height x * J.quotient f x = f x - f (J.point (x,0)) := by
  have hd (s : ℝ) :
      HasDerivAt (fun t ↦ f (J.point (x,t))) (J.height x * J.layer 0 (δ J.vec f) (x,s)) s := by
    have ha := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (J.transverse x s)
    simpa only [layer,pow_zero,one_mul,δ,map_smul,smul_eq_mul] using! ha
  have hc : Continuous (fun t ↦ J.height x * J.layer 0 (δ J.vec f) (x,t)) :=
    continuous_const.mul ((J.layer_reg (δ_reg hf _) _).continuous.comp
      (continuous_const.prodMk continuous_id))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,J.at_one,integral_const_mul] at he
  exact he

end Fiber

end Rays.Divide

end RobustWave
