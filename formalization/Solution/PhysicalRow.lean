module

public import Solution.CylEquation

/-! Exact realization of the normalized coefficients by a physical radius, two frequency pairs, two decay rates and a signed radial orientation. -/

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


def shiftPair (R K e μ c : ℝ) (p q : Tone) :=
  (pair R p q / K^2 - μ*c) / e

def row (L : Symbol) (R d w K e μ : ℝ) (p q : Tone) : Row :=
  ![e,p.k/K,(q.k-p.k)/(K*e),μ,μ⁻¹,p.m/(K*R),q.m/(K*R),
    shiftPair R K e μ L.diag p p,shiftPair R K e μ L.cross p q,
    shiftPair R K e μ L.diag q q,d*w/(R*e)]

structure Size (R w K e : ℝ) : Prop where
  radius : 0 < R
  width : 0 < w
  freq : 0 < K
  eps : 0 < e
  scale : w⁻¹ = K*e

namespace Size
variable (H : Size R w K e)
include H

theorem rates (L : Symbol) (d μ : ℝ) (p q : Tone) :
    Rates (row L R d w K e μ p q) w p q K := by
  have hk := H.freq
  have he := H.eps
  refine ⟨H.width,H.scale,?_,?_⟩
  · change p.k = K*(p.k/K)
    field_simp
  · change q.k-p.k = K*e*((q.k-p.k)/(K*e))
    field_simp

theorem fraction_eq (L : Symbol) (d μ t : ℝ) (p q : Tone) :
    fraction (row L R d w K e μ p q,t/w) = (R+d*t)/R := by
  have hr := H.radius
  have hw := H.width
  have he := H.eps
  change 1+e*(d*w/(R*e)*(t/w)) = _
  field_simp

theorem row_pair {t : ℝ} (hr : R/2 ≤ R+d*t)
    (ha : a 0 = e) (hb : a 10 = d*w/(R*e)) (c μ : ℝ) (p q : Tone) :
    pair (R+d*t) p q =
      K^2 * (μ*c + e*(shiftPair R K e μ c p q +
        p.m/(K*R)*(q.m/(K*R))*radial (a,t/w))) := by
  have hR := H.radius
  have hw := H.width
  have he := H.eps
  have hk := H.freq
  have hy : 0 < R + d*t := by linarith
  let y : Base := (a,t/w)
  have ht : fraction y = (R+d*t)/R := by
    change 1+a 0*(a 10*(t/w)) = _
    rw [ha,hb]
    field_simp
  have hs : 1/2 ≤ fraction y := by rw [ht,le_div_iff₀ hR]; linarith
  have h : e*radial y = (R/(R+d*t))^2-1 := by
    have ht' : fraction y = 1 + e*travel y := by rw [fraction,show col 0 y = e from ha]
    calc
      e*radial y = (1-(fraction y)^2)/(fraction y)^2 := by
        rw [radial,safe_id hs,show col 0 y = e from ha,ht']
        ring
      _ = _ := by rw [ht]; field_simp
  change _ = K^2 * (μ*c + e*(shiftPair R K e μ c p q +
    p.m/(K*R)*(q.m/(K*R))*radial y))
  rw [mul_add e,mul_left_comm e (_*_),h,shiftPair,mul_div_cancel₀ _ he.ne',pair,pair]
  field_simp
  ring

theorem pairings {t : ℝ} (hr : R/2 ≤ R+d*t) (L : Symbol) (μ : ℝ) (p q : Tone) :
    Pairings L (row L R d w K e μ p q) (t/w) (R+d*t) p q K :=
  ⟨H.row_pair (a := row L R d w K e μ p q) hr rfl rfl L.diag μ p p,
   H.row_pair (a := row L R d w K e μ p q) hr rfl rfl L.cross μ p q,
   H.row_pair (a := row L R d w K e μ p q) hr rfl rfl L.diag μ q q⟩

end Size

end Layers

end RobustWave
