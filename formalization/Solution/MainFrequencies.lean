module

public import Solution.Preparation

/-! Physical main-layer frequencies in both signs. The common angular amplitude is the frequency scale and the normalized diagonal equals one. -/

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

variable {U V Y Z m n t b X : ℝ}

variable {D k' K' : ℝ}

namespace Settings
open Axes
variable (S : Settings P r η) {Q L₀ : ℝ}
variable {N i : ℕ} {k₀ : ℝ}

def width (L : ℝ) (N : ℕ) := L/N
def rate (k₀ : ℝ) (N i : ℕ) := k₀ + (i:ℝ)*N
def freq (A k₀ : ℝ) (N i : ℕ) := √((rate k₀ N i)^2 - A)
def eps (A k₀ L : ℝ) (N i : ℕ) := (width L N)⁻¹ / freq A k₀ N i
def mainTone (R A k₀ : ℝ) (N i : ℕ) : Tone :=
  rounded P R (rate k₀ N i) (freq A k₀ N i * S.t)
    (freq A k₀ N i * (phaseSign (i+1)*S.s))

structure Main (S : Settings P r η) (Q L : ℝ) (N : ℕ) : Prop where
  ready : S.Ready Q L
  pos : 0 < L
  short : L ≤ 1
  count : 2 ≤ N
  upper : Q ≤ (N:ℝ)^2
  fine : (N:ℝ)*S.s/(L*Q) ≤ 1
  small : (N:ℝ)*S.s/(L*Q) ≤ S.ρ
  budget : 4*(N:ℝ)^2*S.M*(N/L) ≤ η*Q^2

structure Initial (S : Settings P r η) (Q A k₀ : ℝ) : Prop where
  nonneg : 0 ≤ k₀
  start : k₀ ≤ 2*Q
  lower : (Q/S.s)^2 ≤ k₀^2-A
  abs : |A| ≤ Q^2

theorem neg_init (hQ : 0 < Q) : S.Initial Q (-(Q^2)) 0 := by
  refine ⟨le_rfl,by positivity,?_,by rw [abs_neg,abs_of_nonneg (sq_nonneg _) ]⟩
  rw [zero_pow (by decide),zero_sub,neg_neg]
  have hs := S.axes.s_pos
  have h := div_le_self hQ.le (show 1 ≤ S.s by linarith [S.axes.side])
  gcongr

theorem pos_init (hQ : 0 < Q) : S.Initial Q (Q^2) (high S.s S.t * Q) :=
  ⟨mul_nonneg (zero_le_one.trans S.axes.high_one) hQ.le,
    mul_le_mul_of_nonneg_right S.axes.high_two hQ.le,(S.axes.gap_choice hQ).2.2.le,
    (abs_of_nonneg (sq_nonneg _)).le⟩

theorem step_rate (k₀ : ℝ) (N i : ℕ) : rate k₀ N (i+1) - rate k₀ N i = N := by
  unfold rate
  push_cast
  ring

theorem Initial.rate_pos (H : S.Initial Q A k₀) (N i : ℕ) :
    0 ≤ rate k₀ N i := add_nonneg H.nonneg (by positivity)

theorem Initial.band (H : S.Initial Q A k₀) (hQ : 0 < Q) (N i : ℕ) :
    0 < freq A k₀ N i ∧ Q/S.s ≤ freq A k₀ N i ∧
    freq A k₀ N i ≤ rate k₀ N i + Q ∧ (rate k₀ N i)^2 - (freq A k₀ N i)^2 = A := by
  have h0 := H.rate_pos S N i
  have hk := H.nonneg
  have hs := S.axes.s_pos
  have hm : k₀ ≤ rate k₀ N i := le_add_of_nonneg_right (by positivity)
  have he : (Q/S.s)^2 ≤ rate k₀ N i ^ 2 - A := H.lower.trans (by gcongr)
  have hr := (sq_nonneg _).trans he
  have h₁ : Q/S.s ≤ freq A k₀ N i := by
    exact (Real.sqrt_sq (div_pos hQ hs).le).symm.le.trans (Real.sqrt_le_sqrt he)
  have h₂ : (freq A k₀ N i)^2 = rate k₀ N i ^ 2 - A := Real.sq_sqrt hr
  refine ⟨(div_pos hQ hs).trans_le h₁,h₁,?_,by rw [h₂]; ring⟩
  apply le_of_sq_le_sq _ (add_nonneg h0 hQ.le)
  rw [h₂]
  nlinarith only [(abs_le.mp H.abs).1,mul_nonneg h0 hQ.le]

theorem Main.rate_le (H : S.Main Q L₀ N) (I : S.Initial Q A k₀) (hi : i ≤ N) :
    rate k₀ N i ≤ 3*(N:ℝ)^2 := by
  have h : (i:ℝ)*N ≤ (N:ℝ)^2 := by rw [sq]; gcongr
  unfold rate
  linarith only [I.start,h,H.upper]

theorem Main.freq_le (H : S.Main Q L₀ N) (I : S.Initial Q A k₀) (hi : i ≤ N) :
    freq A k₀ N i ≤ 4*(N:ℝ)^2 := by
  apply (I.band S H.ready.pos N i).2.2.1.trans
  linarith only [H.rate_le S I hi,H.upper]

end Settings
end Layers

end RobustWave
