module

public import Solution.Segment

/-! Translation along the directed radius with rescaling by a common exponential preserves the cylinder equation and the two periods. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}


theorem δ₂_congr (h : u =ᶠ[𝓝 x] v) (a b : Cyl) : δ₂ a b u x = δ₂ a b v x := by
  have e : δ b u =ᶠ[𝓝 x] δ b v := (h.fderiv (𝕜 := ℝ)).mono fun _ he ↦
    DFunLike.congr_fun he b
  exact DFunLike.congr_fun e.fderiv_eq a

theorem op_congr (h : u =ᶠ[𝓝 x] v) (r : ℝ) : op r u x = op r v x := by
  simp only [op,δ₂_congr h]

theorem Fits.congr (h : Fits r A B v x) (he : u =ᶠ[𝓝 x] v) : Fits r A B u x := by
  unfold Fits at *
  rwa [op_congr he,he.eq_of_nhds]

def move (w : ℝ) (x : Cyl) : Cyl := (x.1-w,x.2)

def rebase (w l : ℝ) (u : Cyl → ℝ) : Cyl → ℝ :=
  (fun _ ↦ Real.exp (-l)) * (u ∘ move w)

theorem move_carries (w : ℝ) (a : Cyl) : Carries (move w) a a := by
  have h : move w = fun x : Cyl ↦ id x - (w,0,0) := by
    ext x <;> simp [move]
  rw [h]
  refine ⟨by fun_prop,fun y ↦ ?_⟩
  rw [fderiv_sub_const,fderiv_id]
  rfl

theorem rebase_reg (hu : Sm u) (w l : ℝ) : Sm (rebase w l u) :=
  contDiff_const.mul (hu.comp (move_carries w er).1)

theorem rebase_period (hu : Repeats P u) (w l : ℝ) :
    Repeats P (rebase w l u) := by
  intro i j y
  have h : move w (y+period P i j) = move w y + period P i j := by
    simp [move,period,Prod.mk_add_mk]
  simp only [rebase,Pi.mul_apply,Function.comp_apply,h,hu i j _]

theorem rebase_second (hu : Sm u) (w l : ℝ) (a : Cyl) (x : Cyl) :
    δ₂ a a (rebase w l u) x = Real.exp (-l) * δ₂ a a u (move w x) := by
  have hv : Sm (u ∘ move w) := hu.comp (move_carries w er).1
  rw [rebase,δ₂,δ_const_mul hv,δ_const_mul (δ_reg hv _),Pi.mul_apply]
  exact congrArg (Real.exp (-l) * ·) ((move_carries w a).second hu.contDiffAt)

theorem rebase_op (hu : Sm u) (r w l : ℝ) (x : Cyl) :
    op r (rebase w l u) x = Real.exp (-l) * op r u (move w x) := by
  simp only [op,rebase_second hu]
  ring

theorem Fits.rebase (hu : Sm u) (h : Fits r A B u (move w x)) (l : ℝ) :
    Fits r A B (rebase w l u) x := by
  obtain ⟨V,hV,h'⟩ := h
  refine ⟨V,?_,h'⟩
  rw [rebase_op hu,hV]
  change _ = V*(Real.exp (-l)*u (move w x))
  ring

theorem rebase_model (p : Tone) (w l d b : ℝ) :
    rebase w l (p.model d b) = p.model (l+d) (w+b) := by
  ext x
  change Real.exp (-l) * (Real.exp (-d - p.k*(x.1-w-b))*Real.cos (p.phase x)) =
    Real.exp (-(l+d)-p.k*(x.1-(w+b)))*Real.cos (p.phase x)
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

end Layers

end RobustWave
