module

public import Solution.MainChain

/-! Set the band center to a fixed positive multiple of N cubed. All preliminary and main-layer conditions hold for every sufficiently large integer. -/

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

def scale (Λ : ℝ) (N : ℕ) := (N:ℝ) * √(Λ*N)

theorem scale_sq {Λ : ℝ} (hΛ : 0 < Λ) (N : ℕ) : scale Λ N ^ 2 = Λ*(N:ℝ)^3 := by
  rw [scale,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem scale_top {Λ : ℝ} (hΛ : 0 < Λ) : Tendsto (scale Λ) atTop atTop := by
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact hN.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp (hN.const_mul_atTop hΛ))

theorem large_main (hL : 0 < L₀) (hL' : L₀ ≤ r/2) (hL'' : L₀ ≤ 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ N : ℕ in atTop, S.Main (scale Λ N) L₀ N := by
  let Λ := 4*S.M/L₀/η
  have he := S.ht
  have hm := S.cost
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ S.s/L₀ / √(Λ*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (hN.const_mul_atTop hΛ))
  refine ⟨Λ,hΛ,?_⟩
  filter_upwards [(scale_top hΛ).eventually (S.eventually_ready hL hL'),eventually_ge_atTop 2,
    hN.eventually (eventually_ge_atTop Λ),ht.eventually (gt_mem_nhds (lt_min one_pos S.rho))]
    with n hr hn h₁ h₂
  have hn' : 0 < (n:ℝ) := hΛ.trans_le h₁
  have h₃ : (n:ℝ)*S.s/(L₀*scale Λ n) < min 1 S.ρ := by
    rw [show (n:ℝ)*S.s/(L₀*scale Λ n) = S.s/L₀ / √(Λ*n) by
      unfold scale; field_simp]
    exact h₂
  refine ⟨hr,hL,hL'',hn,?_,(lt_min_iff.mp h₃).1.le,(lt_min_iff.mp h₃).2.le,?_⟩
  · apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [scale_sq hΛ]
    exact (mul_le_mul_of_nonneg_right (show Λ ≤ (n:ℝ) from h₁)
      (pow_nonneg hn'.le 3)).trans_eq (by ring)
  · rw [scale_sq hΛ]
    exact le_of_eq (by unfold Λ; field_simp)

end Settings
end Layers

end RobustWave
