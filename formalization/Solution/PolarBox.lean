module

public import Solution.PolarDeriv

/-! Polar form of the planar wave operator, including the inverse-square correction for the conjugated annular wave. -/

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

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


theorem pol_box (hu : ContDiffAt ℝ ∞ u (pol x)) (hx : 0 < x.1) :
    plain 1 u (pol x) = plain (1/x.1^2) (u ∘ pol) x + 1/x.1*δ er (u ∘ pol) x := by
  rw [plain,plain,pol_rr hu,pol_aa hu,pol_t.second hu,pr_decomp,pa_decomp,
    second_pair hu,second_pair hu]
  field_simp
  linear_combination -x.1*(δ₂ er er u (pol x)+δ₂ ea ea u (pol x))*
    Real.cos_sq_add_sin_sq x.2.1

theorem plain_congr (he : u =ᶠ[𝓝 x] v) (m : ℝ) : plain m u x = plain m v x := by
  simp only [plain,δ₂_congr he]

theorem plane_box_pol (H : Annulus P A B L₀ M T D p u) (hL : 0 < L₀) (hx : 0 < x.1) :
    plain 1 (plane u) (pol x) = power (1/2) x.1 *
      (op x.1 u x + (1/2)*(1-1/2)/x.1^2*u x) := by
  have he : plane u ∘ pol =ᶠ[𝓝 x] weighted (1/2) u := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact plane_pol H.repeats hy
  rw [pol_box (H.plane_reg hL).contDiffAt hx,plain_congr he,δ,he.fderiv_eq]
  have h := conjugate (1/2) (1/x.1^2) hx H.reg.contDiffAt
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at h
  rw [δ] at h
  rw [h,plain,op]
  ring

theorem plane_box (H : Annulus P A B L₀ M T D p u) (hL : 0 < L₀)
    (hx : 0 < ‖coord x‖) :
    plain 1 (plane u) x = power (1/2) ‖coord x‖ *
      (op ‖coord x‖ u (unpol x) + (1/2)*(1-1/2)/‖coord x‖^2*u (unpol x)) := by
  have h := plane_box_pol (x := unpol x) H hL hx
  rw [pol_unpol] at h
  exact h

theorem plane_period (hu : Repeats P u) (x : Cyl) :
    plane u (x+period P 0 1) = plane u x := by
  have he : unpol (x+period P 0 1) = unpol x + period P 0 1 := by
    simp [unpol,period,coord]
  simp only [plane,Function.comp_apply,he,weighted_apply,hu 0 1 _,Prod.fst_add]
  simp [period]

theorem move_box (hu : Sm u) (l : ℝ) (x : Cyl) :
    plain 1 (u ∘ move l) x = plain 1 u (move l x) := by
  simp only [plain,(move_carries l er).second hu.contDiffAt,(move_carries l ea).second
    hu.contDiffAt,(move_carries l et).second hu.contDiffAt]

end Layers

end RobustWave
