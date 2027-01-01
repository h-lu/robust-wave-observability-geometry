module

public import Solution.TwoHalves

/-! A smooth periodic real annular wave for each large index, supported away from the radial singularity and with an exponentially small scalar residual. -/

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

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


theorem Launch.annulus (H : Launch (4*L₀) P A B L₀ M T p)
    (hL : 0 < L₀) (hB : 0 ≤ B) (hD : 0 < D) (he : TailBound M L₀ D)
    (hT : 1 ≤ T) (hA : |A| ≤ T^2) :
    ∃ u, Annulus P A B L₀ M T D p u := by
  obtain ⟨u,hu⟩ := (H.both 1 abs_one).to_half hL hB hD he hT hA
  obtain ⟨v,hv⟩ := (H.both (-1) (by norm_num)).to_half hL hB hD he hT hA
  exact ⟨_,hu.annulus hv H.zero hL hT H.center⟩

open Settings in
theorem annulus_sequence (hp : 0 < P) (hL : 0 < L₀) (hl : L₀ ≤ 1)
    (hη : 0 < η) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ Λ M D : ℝ, 0 < Λ ∧ 0 < M ∧ 0 < D ∧
      ∀ᶠ n : ℕ in atTop, ∃ p u,
        Annulus P (σ*(Λ*(n:ℝ)^3)) (η*(Λ*(n:ℝ)^3)) L₀ M ((n:ℝ)^2) D p u := by
  obtain ⟨S⟩ := settings hp (show 0 < 2*L₀ by positivity) hη
  obtain ⟨Λ,hΛ,h⟩ := S.large_main hL (by linarith) hl
  let M := toneBound P (Axes.limit S.s) (4*L₀+2*L₀)
  have hM : 0 < M := toneBound_pos hp (zero_lt_one.trans_le S.axes.d_ge) (by positivity)
  obtain ⟨D,hD,he⟩ := tail_bound hL hM.le
  refine ⟨Λ,M,D,hΛ,hM,hD,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨p,hp'⟩ := hn.launch (R := 4*L₀) (by linarith) hσ
  have hA : |σ * scale Λ n ^ 2| ≤ ((n:ℝ)^2)^2 := by
    have hh : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
    rw [abs_mul,hh,one_mul,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hn.ready.pos.le hn.upper _
  rw [← scale_sq hΛ]
  exact ⟨p,hp'.annulus hL (by positivity) hD he hn.sq_one hA⟩

end Layers

end RobustWave
