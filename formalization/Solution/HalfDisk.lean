module

public import Solution.FirstContact

/-! Excluding an open half-disk for a fixed central slab by a quadratic time cutoff squared. No minimum quotient at the endpoints is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}

variable {l : ℝ} {L : Vec 2 →L[ℝ] ℝ}
def cap (t : ℝ) := 1 - (1/10000) * t^2
def halfTest (L : Vec 2 →L[ℝ] ℝ) (l : ℝ) (z : ℝ × Vec 2) :=
  2*l * (cap z.1 ^ 2 * (1 + (1/100) * ‖z.2‖ ^ 2)) - L z.2

theorem cap_pos (ht : |t| < 100) : 0 < cap t := by
  unfold cap
  nlinarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
theorem cap_ends (ht : t = -100 ∨ t = 100) : cap t = 0 := by
  rcases ht with rfl|rfl <;> norm_num [cap]

theorem cap_along (z v : ℝ × Vec 2) :
    Along (fun w ↦ cap w.1 ^ 2) z v
      (-z.1/2500 * cap z.1 * v.1)
      ((8-12*cap z.1)/10000 * v.1^2) := by
  have h := ((Along.const z v 1).sub ((Along.time z v).sq.const_mul (1/10000))).sq
  exact h.eq (by unfold cap; ring) (by unfold cap; ring)

theorem half_along (L : Vec 2 →L[ℝ] ℝ) (l : ℝ) (z v : ℝ × Vec 2) :
    Along (halfTest L l) z v
      (2*l * (-z.1/2500 * cap z.1 * v.1 * (1+‖z.2‖^2/100) +
        cap z.1^2 * (⟪z.2,v.2⟫/50)) - L v.2)
      (2*l * ((8-12*cap z.1)/10000 * v.1^2 * (1+‖z.2‖^2/100)
        - z.1*⟪z.2,v.2⟫/62500 * cap z.1 * v.1 + cap z.1^2 * ‖v.2‖^2/50)) := by
  have he := (Along.const z v 1).add ((Along.normSquare z v).const_mul (1/100))
  have h := (((cap_along z v).mul he).const_mul (2*l)).sub (Along.spatial L z v)
  exact h.eq (by ring) (by ring)

theorem half_light (hl : 0 < l) (ht : |z.1| < 100) (hx : ‖z.2‖ ≤ 1) :
    Light (halfTest L l) z := by
  intro v hv
  rw [(half_along L l z (1,v)).second]
  apply mul_pos (by positivity)
  simp only [one_pow,mul_one,hv]
  have he := cap_pos ht
  have hg : z.1 * ⟪z.2,v⟫ ≤ 100 := by
    have h := abs_real_inner_le_norm z.2 v
    rw [hv,mul_one] at h
    apply (le_abs_self _).trans
    rw [abs_mul]
    linarith [mul_le_mul ht.le (h.trans hx) (abs_nonneg _) (by norm_num)]
  have hh := mul_le_mul_of_nonneg_right hg he.le
  have hn := mul_le_mul_of_nonneg_left ((sq_le (norm_nonneg _) hx).trans hx) he.le
  linarith only [hh,hn,sq_nonneg ‖z.2‖,sq_nonneg (cap z.1 - 1/10),he]

theorem Contact.no_half (D : Contact W b F) (hb : 100 < b) (L : Vec 2 →L[ℝ] ℝ)
    (hl : ∀ x, L x ≤ ‖x‖) :
    ∃ z ∈ slab F 100, L z.2 ≤ 0 := by
  by_contra! hall
  obtain ⟨z,hz,ht⟩ := D.middle
  have hm : z ∈ slab F 100 := ⟨hz,by simp [ht]⟩
  have h₀ (w) (hw : w ∈ slab F 100) : halfTest L 0 w < 0 := by
    simpa [halfTest] using hall _ hw
  have h₁ : 0 ≤ halfTest L 1 z := by
    simp [halfTest,cap,ht]
    linarith [hl z.2,D.norm_le hz,sq_nonneg ‖z.2‖]
  obtain ⟨l,hll,w,hw,he,hmx⟩ := first_touch (g := halfTest L) (D.slab_compact 100)
    (by intros; unfold Function.uncurry halfTest cap; fun_prop) h₀ ⟨z,hm,h₁⟩
  have hp : 0 < l := hll.1.lt_of_ne (by rintro rfl; exact (h₀ _ hw).ne he)
  have ht' : |w.1| < 100 := by
    by_contra hn
    have hf := cap_ends (slab_endpoint hw.2 hn)
    simp [halfTest,hf] at he
    exact (hall _ hw).ne he.symm
  have hmax : IsLocalMaxOn (halfTest L l) F w := by
    filter_upwards [slab_interior (F := F) ht'] with y hy
    exact (hmx y hy).trans_eq he.symm
  apply D.no_max hw.1 (abs_lt.mp (ht'.trans hb)) (half_along L l w 0).reg hmax _
    (half_light hp ht' (D.norm_le hw.1))
  intro hw'
  rw [(half_along L l w (0,w.2)).first]
  simp only [mul_zero,zero_mul,zero_add,real_inner_self_eq_norm_sq,hw',one_pow]
  rw [halfTest,hw'] at he
  linarith [hall _ hw]


end DiskUpper

end RobustWave
