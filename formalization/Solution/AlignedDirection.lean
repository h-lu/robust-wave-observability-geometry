module

public import Solution.RelativeLoss

/-! Choice of a unit output direction and the sharp relative-velocity upper bound, including vanishing transverse component. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable {C : ℝ} {α β ξ ζ l : ℝ}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Regular.direction (h : A.Regular a) (hv : gForm B p a.1 v v = 1)
    (β ζ : ℝ) (hz : β^2 + ζ^2 = 1) :
    ∃ w, gForm B p a.2 w w = 1 ∧ A.fy a w = β ∧
      gForm B p a.2 (A.move a (A.tranX a v)) (A.tranY a w) =
        ζ * Real.sqrt (gForm B p a.2 (A.move a (A.tranX a v)) (A.move a (A.tranX a v))) := by
  have he : A.fy a (A.move a (A.tranX a v)) = 0 := by
    rw [h.move_linear hB,(h.transverse_x hv).1]
  obtain ⟨r,hr,hr',hr''⟩ := aligned_unit hB h.1.close.sources.2
    (n:=A.ny a) (v:=A.move a (A.tranX a v)) he
  have hh := add_component (h.ny hB) hr hr' ((gForm_symm _ _ _ _ _).trans hr') β ζ
  refine ⟨_,hh.2.trans hz,hh.1,?_⟩
  rw [tranY,fy,hh.1,add_sub_cancel_left,map_smul,smul_eq_mul,hr'']

theorem Controlled.align (h : A.Controlled a C) (hr : 0 < A.len a)
    (hv : gForm B p a.1 v v = 1) (hξ : 0 ≤ ξ) (hξ' : ξ^2 = 1 - A.fx a v ^ 2)
    (β ζ : ℝ) (hz : β^2 + ζ^2 = 1) :
    ∃ w, gForm B p a.2 w w = 1 ∧ A.fy a w = β ∧
      ∀ l : ℝ, A.len a * A.lengthHess a (l • v,w) (l • v,w) ≤
        (ζ-l*ξ)^2 + 2*C*A.len a ^ 2*((l*ξ)^2+ζ^2) := by
  have hg : A.Regular a := ⟨h.2.1,hr⟩
  obtain ⟨w,hw,hβ,he⟩ := hg.direction hB hv β ζ hz
  have hx := (hg.transverse_x hv).2.trans hξ'.symm
  have hy := (hg.transverse_y hB hw).2
  rw [hβ, show 1-β^2 = ζ^2 by linarith] at hy
  have h₁ := h.2.2.1 (A.tranX a v)
  have h₂ := h.2.2.2.1 (A.tranY a w)
  have h₃ := h.2.2.2.2 (A.tranX a v)
  rw [first_error,hx] at h₁
  rw [last_error,hy] at h₂
  rw [move_error,hx] at h₃
  have hH := mul_nonneg h.1.le (sq_nonneg (A.len a))
  have hn := metric_nn B hg.1.close.sources.2 (A.move a (A.tranX a v))
  have hd := root_error hH hξ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hn]; exact h₃)
  refine ⟨w,hw,hβ,fun l ↦ ?_⟩
  rw [hg.transverse hB,tranX_scale,map_smul (A.firstBlock a),smul_apply,map_smul,
    map_smul (A.move a), map_smul (gForm B p a.2),smul_apply,he]
  simp only [smul_eq_mul]
  convert relative_loss hH h₁ h₂ hd l using 1 <;> ring

end Flight

end Rays

end RobustWave
