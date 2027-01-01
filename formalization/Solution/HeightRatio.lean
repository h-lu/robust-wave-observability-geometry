module

public import Solution.MassMesh

/-! The window width pays for both the amplitude ratio and the jet normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}


variable {j : ℕ} {α N u : ℝ}
omit [IsManifold Iₘ ∞ X]
theorem Rung.weights (h : Rung j α N p₀) (ht : |u-P₀.φ q₀.2| ≤ resolution j) :
    P₀.ratio p₀ u q₀ ≤ p₀.μ ∧ (P₀.ratio p₀ u q₀)⁻¹ ≤ p₀.μ := by
  rw [ratio,weight,←exp_neg,←exp_add,←exp_neg,h.amp,←h.level,exp_le_exp,exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 p₀.lpos.le
  have hg := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 p₀.lpos.le
  constructor <;> linarith only [hh,hg]

theorem Rung.budget (h : Rung j α N p₀) (ht : |u-P₀.φ q₀.2| ≤ resolution j) :
    ∃ c, |c| ≤ p₀.μ^5 ∧ (length p₀)⁻¹^2 = c * P₀.ratio p₀ u q₀ := by
  have hp := p₀.pos
  have hv : 0 < P₀.ratio p₀ u q₀ := by unfold ratio weight;positivity
  refine ⟨p₀.μ^4 * (P₀.ratio p₀ u q₀)⁻¹,?_,?_⟩
  · rw [abs_of_pos (by positivity),pow_succ p₀.μ 4]
    exact mul_le_mul_of_nonneg_left (h.weights ht).2 (by positivity)
  rw [length,inv_inv,mul_assoc,inv_mul_cancel₀ hv.ne',mul_one,←pow_mul]

omit [MeasurableSpace X] in
theorem scale_tick {l K : ℝ} {Q : ℝ} (hk : (k:ℝ) ≤ p₀.μ)
    (hd : 0 < l) (hl : l⁻¹ ≤ p₀.μ) (hK : 0 ≤ K)
    (hs : p₀.μ^2 * (K * exp (-p₀.l/2)) ≤ 1) (he : |Q| ≤ exp (-p₀.l/2)) :
    k * (K * |Q|) ≤ l := by
  have hp := p₀.pos
  have h₀ : l⁻¹ * (k * (K * |Q|)) ≤ 1 := by
    rw [sq,mul_assoc] at hs
    exact le_trans (by gcongr) hs
  rw [←div_eq_inv_mul,div_le_one hd] at h₀
  exact h₀

end Recovery.Compass.Plan

end RobustWave
