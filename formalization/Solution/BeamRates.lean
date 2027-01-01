module

public import Solution.BeamOrders

/-! All-order bounds and superpolynomial decay of the residual along arbitrary comparable scales. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric Lorentz.Repair
open Packet (word word_nil word_cons word_reg)
variable {d m n : ℕ} {u v z y : Site d} {T S : Tube d} {D : Beam d} {w : List (Site d)}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {ι : Type*} {R : Scale ι} {W : Weight R} {Z : Track d (Vec d) W}
  {A : ι → Beam d} {f g : ι → Site d → ℝ} {e : ℤ} {c : Bool}


structure Range (R : Scale ι) (A : ι → Beam d) : Prop where
  valid : ∀ᶠ i in R.l, (A i).Valid
  growth : ∀ᶠ i in R.l, R.ρ i ≤ (A i).K
  scale : Poly R (fun i ↦ (A i).K)
  freq : Poly R (fun i ↦ (A i).freq)
  labels : ∃ M : ℝ, ∀ᶠ i in R.l, ‖(A i).ξ‖ ≤ M

namespace Range
variable (h : Range R A)
include h

theorem large : Tendsto (fun i ↦ (A i).K) R.l atTop :=
  tendsto_atTop_mono' R.l h.growth R.large

theorem cap (T : Tube d) (Z : Track d (Vec d) W) (w : List (Site d)) :
    ∀ᶠ i in R.l, (A i).Cap T w (Z.atPt i) := by
  obtain ⟨M,hM⟩ := h.labels
  have ho := T.order_large.comp h.large
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ho
  filter_upwards [h.valid,h.large.eventually T.order_valid,ho.eventually
    (eventually_ge_atTop w.length),hn.eventually (eventually_ge_atTop ‖w.get‖),
    hn.eventually (eventually_ge_atTop 1),hn.eventually (eventually_ge_atTop M),hM,
    hn.eventually (eventually_ge_atTop (‖Z.limit‖+1)),
    Z.tend.norm.eventually (ge_mem_nhds (show ‖Z.limit‖ < ‖Z.limit‖+1 by linarith))]
    with i hv hb hl hu h₁ hm hξ hz hz'
  exact ⟨hv,hb,hl,hu,h₁,hξ.trans hm,le_trans hz' hz⟩

theorem poly_words (T : Tube d) (Z : Track d (Vec d) W) (w : List (Site d)) :
    Poly R (fun i ↦ word w ((A i).wave T) (Z.atPt i)) ∧
    Poly R (fun i ↦ word w ((A i).err T) (Z.atPt i)) := by
  have hP := (h.freq.pow w.length).mul h.scale
  constructor <;> apply hP.mono <;> filter_upwards [h.cap T Z w] with i hi <;>
    simp only [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow,abs_of_pos hi.pos] <;>
      first | exact hi.words.1 | exact hi.words.2

theorem fast (T : Tube d) :
    Rapid R (fun i ↦ ((A i).ratio ^ T.order (A i).K) * (A i).K^2) := by
  suffices hh : Rapid R (fun i ↦ (A i).ratio ^ T.order (A i).K) from hh.mul (h.scale.pow 2)
  intro j
  filter_upwards [h.valid,h.growth,R.one,(T.order_large.comp h.large).eventually
    (eventually_ge_atTop (-j).toNat)] with i hv hk h₁ hi
  change (-j).toNat ≤ T.order (A i).K at hi
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hv.small.trans
    (inv_anti₀ (by linarith : 0 < R.ρ i) hk)) _).trans ?_
  rw [inv_pow,← zpow_natCast,← zpow_neg]
  exact zpow_le_zpow_right₀ h₁ (by omega)

theorem field (T : Tube d) (Z : Track d (Vec d) W) :
    Jets Z 0 false (fun i ↦ (A i).wave T) :=
  word_poly (fun i ↦ (A i).wave_reg T) fun w ↦ (h.poly_words T Z w).1

theorem source (T : Tube d) (Z : Track d (Vec d) W) :
    Jets Z 0 true (fun i ↦ (A i).source T) := by
  have h₁ : Jets Z 0 true (fun i _ ↦ ((A i).ratio ^ T.order (A i).K) * (A i).K^2) :=
    StarFront.bound_constant Z (Grade.quick (by simpa using h.fast T))
  have h₂ : Jets Z 0 false (fun i ↦ (A i).err T) :=
    word_poly (fun i ↦ (A i).err_reg T) fun w ↦ (h.poly_words T Z w).2
  exact h₁.mul h₂

end Range

end Rays.Waves

end RobustWave
