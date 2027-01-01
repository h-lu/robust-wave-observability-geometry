module

public import Solution.DistanceDerivatives

/-! The radial rows drop out of the spatial length Hessian exactly. -/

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


theorem form_drop {g : TwoForm (Vec d)} {n v : Vec d} {α : ℝ}
    (h₁ : g n v = α) (h₂ : g v n = α) (hn : g n n = 1) :
    g (v - α • n) (v - α • n) = g v v - α ^ 2 := by
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,h₁,h₂,hn]
  ring

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Regular.tran_first (h : A.Regular a) (v : Vec d) :
    A.firstBlock a (A.tranX a v) (A.tranX a v) = A.firstBlock a v v - A.fx a v ^ 2 :=
  form_drop (h.first hB v) ((h.1.first_symm hB v (A.nx a)).trans (h.first hB v))
    ((h.first hB _).trans h.nx)

theorem Regular.tran_last (h : A.Regular a) (w : Vec d) :
    A.lastBlock a (A.tranY a w) (A.tranY a w) = A.lastBlock a w w - A.fy a w ^ 2 :=
  form_drop (h.last hB w) ((h.1.last_symm hB w (A.ny a)).trans (h.last hB w))
    ((h.last hB _).trans (h.ny hB))

theorem Regular.tran_move (h : A.Regular a) (v w : Vec d) :
    gForm B p a.2 (A.move a (A.tranX a v)) (A.tranY a w) =
      gForm B p a.2 (A.move a v) w - A.fx a v * A.fy a w := by
  have he : gForm B p a.2 (A.move a v) (A.ny a) = A.fx a v := by
    rw [gForm_symm]
    exact h.move_linear hB v
  have hh : gForm B p a.2 (A.ny a) w = A.fy a w := rfl
  simp only [tranX,tranY,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    h.move_normal hB,h.ny hB,he,hh]
  ring

theorem Regular.transverse (h : A.Regular a) (v w : Vec d) :
    A.len a * A.lengthHess a (v,w) (v,w) =
      A.firstBlock a (A.tranX a v) (A.tranX a v) +
      A.lastBlock a (A.tranY a w) (A.tranY a w) -
      2 * gForm B p a.2 (A.move a (A.tranX a v)) (A.tranY a w) := by
  rw [h.hessian hB,h.df hB,h.1.split hB,h.tran_first hB,h.tran_last hB,h.tran_move hB]
  dsimp only
  ring

omit [IsManifold (Iₑ d) ∞ X] hB in
theorem tranX_scale (A : Flight B p x) (a : Phase d) (v : Vec d) (l : ℝ) :
    A.tranX a (l • v) = l • A.tranX a v := by
  rw [tranX,tranX,map_smul,smul_eq_mul,mul_smul,smul_sub]

end Flight

end Rays

end RobustWave
