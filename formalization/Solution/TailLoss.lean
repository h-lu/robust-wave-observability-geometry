module

public import Solution.HeightRatio

/-! The residual saving survives a first derivative and the outward frame coefficient. -/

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


omit [IsManifold Iₘ ∞ X] [MeasurableSpace X] in
theorem tail_price (hg : p₀.Good 16) {k : ℕ} (hk : k ≤ 8) :
    p₀.N^k*exp (-p₀.l) ≤ exp (-p₀.l/2) := by
  have hp := p₀.lpos.trans_le p₀.amplifies
  have hn : p₀.N ≤ p₀.μ := (le_abs_self _).trans p₀.carrier
  have hh := hg.2
  norm_num at hh
  apply (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hp.le hn k).trans
    (pow_le_pow_right₀ p₀.one hk)) (exp_pos _).le).trans
  rw [←exp_log p₀.pos,←exp_nat_mul,←exp_add,exp_le_exp]
  norm_num
  linarith

omit [IsManifold Iₘ ∞ X] in
theorem ChartBlock.frame_bound (L : ChartBlock B r) :
    ∀ᶠ N : ℝ in atTop, ∀ q ∈ L.K, ‖L.guide.normal (chartAt V L.guide.p q)‖ ≤ N := by
  have hc : Continuous (L.guide.normal) := L.guide.U.reg.continuous.clm_apply continuous_const
  obtain ⟨C,hC⟩ := L.compact.exists_bound_of_continuousOn
    (hc.comp_continuousOn ((chartAt V L.guide.p).continuousOn.mono
      (show L.K ⊆ (chartAt V L.guide.p).source from fun _ h ↦ (L.valid h).1)))
  exact (eventually_ge_atTop C).mono fun _ hn q hq ↦ (hC q hq).trans hn

variable {a₁ : ℝ × X → ℝ}
omit [MeasurableSpace X] [IsManifold Iₘ ∞ X] in
theorem tail_value (hg : p₀.Good 16)
    (h : localNorm (d:=d) p 0 a₁ q₀ ≤ p₀.N^(0+6)*exp (-p₀.l)) :
    |page p a₁ q₀.1 ((cₚ) q₀.2)| ≤ exp (-p₀.l/2) := by
  rw [localNorm,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  exact h.trans (tail_price hg (by decide))

omit [MeasurableSpace X] in
theorem tail_normal (hg : p₀.Good 16) (ha : Reg a₁) (hq : q₀.2 ∈ (cₚ).source)
    (h : localNorm (d:=d) p 1 a₁ q₀ ≤ p₀.N^(1+6)*exp (-p₀.l)) (n : V) (hn : ‖n‖ ≤ p₀.N) :
    |δ n (page p a₁ q₀.1) ((cₚ) q₀.2)| ≤ exp (-p₀.l/2) := by
  rw [localNorm,norm_iteratedFDeriv_one] at h
  have he : δ n (page p a₁ q₀.1) ((cₚ) q₀.2) =
      fderiv ℝ (localField p a₁) (coord p q₀) (0,n) :=
    (Lorentz.chart_dx (w:=coord p q₀) ha ((cₚ).map_source hq) n).symm
  rw [he,←Real.norm_eq_abs]
  apply ((ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul h (show ‖((0,n):Site (d+1))‖ ≤ p₀.N by simpa [Prod.norm_def] using hn)
      (norm_nonneg _) (by have := p₀.lpos.trans_le p₀.amplifies; positivity))).trans
  apply le_trans _ (tail_price hg (k:=8) le_rfl)
  exact le_of_eq (by ring)

end Recovery.Compass.Plan

end RobustWave
