module

public import Solution.RayPullback

/-! Smooth geometric spreading along the rays of a fixed tube. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}


theorem slice_deriv (F : Base d → ℝ) (hF : Sm F) (ξ : Vec d) (u : Site d) :
    δ u (fun z ↦ F (ξ,z)) = fun z ↦ δ (0,u) F (ξ,z) := by
  ext z
  have hp := (hF.differentiable (by simp) (ξ,z)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) ξ z)
  change fderiv ℝ (F ∘ fun z ↦ (ξ,z)) z u = _
  rw [hp.fderiv]
  rfl

def rate (x : Base d) := T.op.box (T.phi x.1) x.2 / 2
def damp (J : Env d × ℝ) := T.rate (T.visit J).2.1
def factor (J : Env d × ℝ) := exp (-prim T.damp J)

theorem rate_reg : Sm T.rate := by
  unfold rate Operator.box phi
  simp only [slice_deriv T.phase T.phase_reg,slice_deriv _ (δ_reg T.phase_reg _)]
  exact ((ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((T.op.reg i j).comp contDiff_snd).mul (δ_reg (δ_reg T.phase_reg _) _)).add
      (ContDiff.sum fun i _ ↦ ((T.op.smooth i).comp contDiff_snd).mul
        (δ_reg T.phase_reg _))).div_const _

theorem damp_reg : Sm T.damp := T.rate_reg.comp T.visit_reg.snd.fst

theorem factor_reg : Sm T.factor := contDiff_exp.comp (prim_reg T.damp_reg).neg

theorem factor_deriv (Y : Env d) (s : ℝ) :
    HasDerivAt (fun t ↦ T.factor (Y,t)) (-T.factor (Y,s) * T.damp (Y,s)) s := by
  rw [neg_mul,←mul_neg]
  exact (prim_deriv T.damp_reg Y s).neg.exp

theorem factor_pos (J : Env d × ℝ) : 0 < T.factor J := exp_pos _

theorem factor_zero (Y : Env d) : T.factor (Y,0) = 1 := by simp [factor]

end Tube

end Rays.Waves

end RobustWave
