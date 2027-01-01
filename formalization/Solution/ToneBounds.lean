module

public import Solution.LargeIndex

/-! Uniform polynomial bounds at the central and outer pure modes. Only the size of the two branches of angular frequencies matters here. -/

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


structure Controlled (p : Tone) (C : ℝ) : Prop where
  nonneg : 0 ≤ p.k
  rate : p.k ≤ C
  angle : |p.m| ≤ C
  time : |p.τ| ≤ C

def toneBound (P D R : ℝ) := 4 + omega P + (1+R)*4*D

theorem toneBound_pos (hp : 0 < P) (hD : 0 < A) (hR : 0 ≤ R) :
    0 < toneBound P A R := by
  have h := omega_pos hp
  unfold toneBound
  positivity

theorem rounded_bound {D z m t : ℝ} (hp : 0 < P) (hD : 0 < D) (hR : |r| ≤ R)
    (hz : 1 ≤ z) (h0 : 0 ≤ k) (hk : k ≤ 3*z) (hf : 0 ≤ K) (hK : K ≤ 4*z)
    (hm : |m| ≤ D) (ht : |t| ≤ D) :
    Controlled (rounded P r k (K*m) (K*t)) (toneBound P D R * z) := by
  have hr := (abs_nonneg _).trans hR
  have hz' := zero_le_one.trans hz
  have h := omega_pos hp
  have h₀ : 3 ≤ toneBound P D R := by
    unfold toneBound
    linarith [show 0 ≤ (1+R)*4*D by positivity]
  refine ⟨h0,hk.trans (mul_le_mul_of_nonneg_right h₀ hz'),?_,?_⟩
  · have h₁ : |r*(K*m)| ≤ R*(4*z*D) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hf]
      exact mul_le_mul hR (mul_le_mul hK hm (abs_nonneg _) (by positivity))
        (by positivity) hr
    have h₂ := add_le_add (round_m P r k (K*m) (K*t)) h₁
    have e := (abs_add_le ((rounded P r k (K*m) (K*t)).m-r*(K*m)) (r*(K*m))).trans h₂
    rw [sub_add_cancel] at e
    apply e.trans
    unfold toneBound
    linarith only [hz,mul_nonneg h.le hz',mul_nonneg hz' hD.le]
  · have h₁ : |K*t| ≤ 4*z*D := by
      rw [abs_mul,abs_of_nonneg hf]
      exact mul_le_mul hK ht (abs_nonneg _) (by positivity)
    have h₂ := add_le_add (round_t hp r k (K*m) (K*t)) h₁
    have e := (abs_add_le ((rounded P r k (K*m) (K*t)).τ-K*t) (K*t)).trans h₂
    rw [sub_add_cancel] at e
    apply e.trans
    unfold toneBound
    linarith only [hz,le_mul_of_one_le_right h.le hz,
      show 0 ≤ R*D*z by positivity]

end Layers

end RobustWave
