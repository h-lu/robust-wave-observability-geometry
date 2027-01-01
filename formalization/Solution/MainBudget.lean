module

public import Solution.MainFrequencies

/-! Uniform width, frequency increment and potential error estimates throughout the main annulus. -/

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
namespace Main
variable {S : Settings P r η} (H : S.Main Q L₀ N) (I : S.Initial Q A k₀)
include H

theorem positive : 0 < N := by have := H.count; omega
theorem n_pos : 0 < (N:ℝ) := by exact_mod_cast H.positive
theorem wp : 0 < width L₀ N := div_pos H.pos H.n_pos
theorem wl : width L₀ N ≤ L₀ := div_le_self H.pos.le (by exact_mod_cast H.positive)
theorem step_bound : (N:ℝ) ≤ (width L₀ N)⁻¹ := by
  rw [width,inv_div,le_div_iff₀ H.pos]
  exact mul_le_of_le_one_right H.n_pos.le H.short

include I
theorem es (i : ℕ) : (width L₀ N)⁻¹ = freq A k₀ N i * eps A k₀ L₀ N i :=
  (mul_div_cancel₀ _ (I.band S H.ready.pos N i).1.ne').symm

theorem ep (i : ℕ) : 0 < eps A k₀ L₀ N i :=
  div_pos (inv_pos.mpr H.wp) (I.band S H.ready.pos N i).1

theorem upper_e (i : ℕ) : eps A k₀ L₀ N i ≤ N*S.s/(L₀*Q) := by
  have hQ := H.ready.pos
  have hs := S.axes.s_pos
  have hL := H.pos
  have h₁ := (I.band S hQ N i).2.1
  rw [eps,width,inv_div]
  calc
    (N:ℝ)/L₀/freq A k₀ N i ≤ N/L₀/(Q/S.s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
    _ = _ := by field_simp

theorem relative_width (hi : i ≤ N) : width L₀ N ≤ 4*eps A k₀ L₀ N i := by
  have hN := H.n_pos
  have hL := H.pos
  have hK := (I.band S H.ready.pos N i).1
  have h : width L₀ N ^ 2 * freq A k₀ N i ≤ 4 := by
    calc
      _ ≤ (L₀/N)^2 * (4*(N:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (H.freq_le S I hi) (sq_nonneg _)
      _ = 4*L₀^2 := by field_simp
      _ ≤ 4 := by nlinarith only [H.short,hL]
  rw [eps,← mul_div_assoc,le_div_iff₀ hK,← div_eq_mul_inv,le_div_iff₀ H.wp]
  linarith only [h]

theorem cost_bound (hi : i ≤ N) : (freq A k₀ N i)^2*(S.M*eps A k₀ L₀ N i) ≤ η*Q^2 := by
  have hK := (I.band S H.ready.pos N i).1
  have hL := H.pos
  have hM := S.cost
  calc
    _ = freq A k₀ N i*S.M*(N/L₀) := by rw [eps,width,inv_div]; field_simp
    _ ≤ 4*(N:ℝ)^2*S.M*(N/L₀) := by gcongr; exact H.freq_le S I hi
    _ ≤ _ := H.budget

theorem jump (i : ℕ) :
    Jump (limit S.s) 1 A (rate k₀ N i) (rate k₀ N (i+1))
      (freq A k₀ N i) (freq A k₀ N (i+1)) (eps A k₀ L₀ N i) := by
  obtain ⟨hK,hs,_,hA⟩ := I.band S H.ready.pos N i
  obtain ⟨hK',_,_,hB⟩ := I.band S H.ready.pos N (i+1)
  have hQ := H.ready.pos
  have he := (H.upper_e I i).trans H.fine
  have hn : (N:ℝ) ≤ freq A k₀ N i := H.step_bound.trans
    ((H.es I i).le.trans (mul_le_of_le_one_right hK.le he))
  have hk : rate k₀ N i ≤ freq A k₀ N i + Q := by
    apply le_of_sq_le_sq _ (add_nonneg hK.le hQ.le)
    nlinarith only [hA,(abs_le.mp I.abs).2,mul_nonneg hK.le hQ.le]
  have hq := (div_le_iff₀ S.axes.s_pos).mp hs
  refine ⟨S.axes.d_ge,abs_one,by rwa [mul_one],by rwa [mul_one],
    I.rate_pos S _ _,sub_nonneg.mp (by rw [step_rate]; exact H.n_pos.le),?_,
    by rw [step_rate,← H.es I i]; exact H.step_bound,hK,hK',H.ep I _⟩
  unfold limit
  nlinarith only [hk,hn,hq,step_rate k₀ N i,hK,mul_pos S.axes.s_pos hK]

end Main
end Settings
end Layers

end RobustWave
