module

public import Solution.ChoiceShifts

/-! §6, the two pointwise bad events with the powers needed for the nets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
variable {J : Type*} {R : (J → ℝ) → Reading d} {F : (I → ℝ) → Reading d}
    {c : ℝ}

theorem Drive.closed (D : Drive K R) :
    IsClosed {u | (R u).Test τ c K} := by
  have hv : Continuous (fun x ↦ (R x).v) := D.rowCont.fst
  have hp : Continuous (fun x ↦ (R x).p) := D.rowCont.snd
  have hq : Continuous (fun x ↦ (R x).Q) :=
    (hp.snd.inner hp.snd).sub (hp.fst.mul hp.fst)
  have hr : Continuous (fun x ↦ (R x).residual c) := D.qCont.sub ((continuous_const (y := c)).smul hp)
  exact (isClosed_le hv.abs continuous_const).inter
    ((isClosed_le hq.abs continuous_const).inter
      ((isClosed_le hr.norm continuous_const).inter (isClosed_le continuous_const hp.fst.abs)))

theorem Good.ordinary (h : Good K F) (hτ : 0 < τ) :
    risk {u | ‖(F u).row‖ ≤ τ} ≤ exp 2 * (K^2 * (2*τ))^finrank ℝ (Row d) := by
  obtain ⟨hk,t,ht,R,he,⟨D⟩⟩ := h
  have ha : 0 < K := by linarith
  simp only [he]
  exact local_small t (isClosed_le D.rowCont.norm (continuous_const (y := τ))).measurableSet
    (by positivity) (by rw [← mul_div_assoc,mul_one]; exact (div_le_one ha).mpr ht)
    (by positivity) (D.ordinary hk τ)

theorem Good.lorentz (h : Good K F) (hτ : 0 < τ) (hsmall : 2*τ ≤ (1/K)^2) (hc : |c| ≤ K) :
    risk {u | (F u).Test τ c K} ≤ exp 2 * (price K * τ)^finrank ℝ (Extra d) := by
  obtain ⟨hk,t,ht,R,he,⟨D⟩⟩ := h
  have ha : 0 < K := by linarith
  simp only [he]
  exact local_small t D.closed.measurableSet (by positivity)
    (by rw [← mul_div_assoc,mul_one]; exact (div_le_one ha).mpr ht)
    (mul_pos (price_pos hk) hτ) (D.lorentz hk hc hτ hsmall)

end Select

end RobustWave
