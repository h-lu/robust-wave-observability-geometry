module

public import Solution.InputCap

/-! The cutoff is inactive on an ambient neighborhood of each null tangent, so the full comparison is unchanged there. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}

namespace Axes
variable {P : Axes}


variable {η : ℝ}

theorem clipped_eq (P : Axes) (s η : ℝ) (hm : 0 < m) (hb : m < b) (ht : |t| < m) :
    P.clipped m b η =ᶠ[𝓝 (t,s)] P.cost := by
  filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds ht)] with z hz
  rw [clipped,cap_zero hm hb hz,add_zero]

theorem Valid.clipped_transfer (h : P.Valid C s) (hp : P.Smooth) (t η : ℝ)
    (hm : 0 < m) (hb : m < b) (hu : |P.f s| + 2*(P.H s-P.w s) < m) :
    Transfers (P.clipped m b η) C t s := by
  intro R hr hz a ha ht
  by_cases htm : |t| < m
  · exact ((h.transfers hp t).of_eq (clipped_eq P s η hm hb htm)) _ hr hz _ ha ht
  rw [h.clipped_in hp] at ht
  have hn : 0 ≤ (t-P.f s)*(deriv (cap m b η) (t^2)*(2*t)) := by
    have hw : |P.f s| < |t| := by linarith [h.narrow]
    have hf := (abs_lt.mp hw)
    have hx : 0 ≤ (t-P.f s)*(2*t) := by
      rcases le_total 0 t with hi|hi
      · rw [abs_of_nonneg hi] at hf
        exact mul_nonneg (sub_nonneg.mpr hf.2.le) (by positivity)
      rw [abs_of_nonpos hi] at hf
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hf.1]) (by linarith)
    rw [mul_left_comm]
    exact mul_nonneg (cap_mono hm hb η).deriv_nonneg hx
  have hl : R^2+P.Q s*(t-P.f s)^2 ≤ P.w s^2 := by
    dsimp [clipped,cost] at hz
    linarith only [hz,cap_nn m b η (t^2)]
  have hbound := h.tangent_range ha hn hl ht
  have hu' := abs_sub_abs_le_abs_sub t (P.f s)
  exact (htm (by linarith)).elim

theorem NearAt.fits (h : P.NearAt C b η s) (hp : P.Smooth)
    (hm : 0 < m) (hb : m < b) (hu : |P.f s| + 2*(P.H s-P.w s) < m) :
    Fits (P.clipped m b η) C b η s := by
  have hw : P.w s < η := by linarith [h.short,h.narrow,abs_nonneg (P.f s-s)]
  refine ⟨h.clipped_reg hp _ _ _,fun t ↦ h.clipped_transfer hp t _ hm hb hu,?_,?_⟩
  · intro t ht
    apply abs_lt.mp
    by_contra! hn
    rw [clipped,cap_out hm hb hn] at ht
    linarith [h.toValid.short hw t,sq_nonneg η]
  intro t
  exact (h.toValid.short hw t).trans_le (le_add_of_nonneg_right (cap_nn m b η (t^2)))

theorem NearAt.localized (h : P.NearAt C b η s) (ht : P.clipped m b η (t,s) ≤ 0) : |t-s| < η := by
  have h' : P.cost (t,s) ≤ 0 := (le_add_of_nonneg_right (cap_nn m b η (t^2))).trans ht
  exact (abs_sub_le t (P.f s) s).trans_lt
    ((add_le_add_left (h.displacement h') _).trans_lt h.short)

end Axes

end Profile

end RobustWave
