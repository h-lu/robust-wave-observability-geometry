module

public import Solution.RingNorm
public import Solution.AbsorbPotential

/-! Combining the initial ball and residual estimates. All losses from volume and the derivatives of the cutoff are polynomial. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

open Metric
variable {m₀ : ℝ} {Ω : Set (Vec d)}

theorem annular_gap (d : ℕ) (hL : 0 < L) (hm : 0 < m₀) (K D S : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ X Y : ℝ, m₀ ≤ T^d*Y →
      X ≤ K * (Real.exp (-(L/4*T)) * (D*T^2)) * S → Real.exp (L/8*T)*X < Y := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Propagation.poly_exp (2*K*D*S/m₀) (show 0 < L/8 by positivity) (d+2)]
    with T hT he
  intro X Y hy hx
  have he' : K*D*S*T^(d+2) < m₀*Real.exp (L/8*T) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm] at he
    linarith only [he,mul_pos hm (Real.exp_pos (L/8*T))]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ T^d by positivity)
  apply lt_of_lt_of_le _ hy
  calc
    _ ≤ T^d * (Real.exp (L/8*T) * (K * (Real.exp (-(L/4*T)) * (D*T^2)) * S)) := by
      gcongr
    _ = K*D*S*T^(d+2) / Real.exp (L/8*T) := by
      rw [eq_div_iff (Real.exp_pos _).ne',pow_add,
        show Real.exp (-(L/4*T)) = (Real.exp (L/8*T) * Real.exp (L/8*T))⁻¹ by
          rw [← Real.exp_add,Real.exp_neg]; ring_nf]
      field_simp
    _ < m₀ := (div_lt_iff₀ (Real.exp_pos _)).mpr he'

theorem annular_size (hΩ : SmoothDomain Ω) (hp : 0 < P)
    (hL : 0 < L) (hl : L ≤ 1) (hij : i ≠ j) (hsub : active i a L ⊆ Ω)
    (b : ℝ) {σ η : ℝ} (hσ : σ = 1 ∨ σ = -1) (hη : 0 < η) :
    ∃ Λ K c : ℝ, 0 < Λ ∧ 0 < K ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ B M D p u,
        Annulus P (σ*(Λ*(n:ℝ)^3)) B L M ((n:ℝ)^2) D p u ∧
        B+K ≤ η*(Λ*(n:ℝ)^3) ∧
        Real.exp (c*(n:ℝ)^2) * l2 (slab (flat Ω).vol b)
          (residual (flat Ω)
            (scalar (select (σ*(Λ*(n:ℝ)^3)) (η*(Λ*(n:ℝ)^3)) (spun i a b L u)))
            (line ∘ spun i a b L u)) <
          l2 (flat Ω).vol (fun x ↦ line (spun i a b L u (-b,x))) := by
  obtain ⟨Λ,M,D,hΛ,hM,hD,hs⟩ := annulus_sequence hp hL hl (half_pos hη) hσ
  obtain ⟨k,K,hg⟩ := geo_bounds d hL
  obtain ⟨ε,hε,he⟩ := amplitude_ball hL hM hij a b hg
  have hh := annular_gap d hL (mass_pos d hg.lower hε) K D (size Ω b)
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^2) atTop atTop := by
    simpa only [sq] using hn.atTop_mul_atTop₀ hn
  have hc : Tendsto (fun n : ℕ ↦ η/2*(Λ*(n:ℝ)^3)) atTop atTop := by
    simp only [pow_succ _ 2]
    exact ((ht.atTop_mul_atTop₀ hn).const_mul_atTop hΛ).const_mul_atTop (half_pos hη)
  refine ⟨Λ,K,L/8,hΛ,hg.upper,by positivity,?_⟩
  filter_upwards [hs,ht.eventually hh,ht.eventually (eventually_ge_atTop 1),
    hc.eventually (eventually_ge_atTop K)] with n ha hh' hT hk
  obtain ⟨p,u,H⟩ := ha
  have hC : η/2*(Λ*(n:ℝ)^3)+K ≤ η*(Λ*(n:ℝ)^3) := by linarith
  refine ⟨_,M,D,p,u,H,hC,hh' _ _ ?_ (hg.l2_error H hΩ hL hD i a b hC)⟩
  have hv := he H hT
  have hw := line.continuous.comp ((H.spun_reg hL i a b).continuous.comp
    ((continuous_const (y := -b)).prodMk (continuous_id (X := Vec d))))
  refine mass_est hΩ hT hg.lower hε hw (fun y hy ↦ hsub (hv y hy).1) ?_
  intro y hy
  rw [line_norm]
  exact (hv y hy).2

end Layers

end RobustWave
