module

public import Solution.LayerChain

/-! Spatial angular frequencies and temporal frequencies are rounded once at each interface. The errors are bounded independently of their size. -/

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


def omega (P : ℝ) := 2*π/P

def rounded (P R k m t : ℝ) : Tone :=
  ⟨k,⌊R*m⌋,⌊t/omega P⌋ * omega P⟩

theorem omega_pos (hp : 0 < P) : 0 < omega P := by unfold omega; positivity

theorem rounded_integral (hp : 0 < P) (R k m t : ℝ) : (rounded P R k m t).Integral P := by
  refine ⟨⟨⌊R*m⌋,rfl⟩,⌊t/omega P⌋,?_⟩
  change (⌊t/omega P⌋:ℝ)*omega P*P = _
  rw [mul_assoc,omega,div_mul_cancel₀ _ hp.ne']

theorem round_err (x : ℝ) : |(⌊x⌋:ℝ)-x| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le x))]
  linarith only [Int.lt_floor_add_one x]

theorem round_m (P R k m t : ℝ) : |(rounded P R k m t).m - R*m| ≤ 1 := round_err _

theorem round_t (hp : 0 < P) (R k m t : ℝ) : |(rounded P R k m t).τ - t| ≤ omega P := by
  have h := omega_pos hp
  change |(⌊t/omega P⌋:ℝ)*omega P-t| ≤ _
  rw [show (⌊t/omega P⌋:ℝ)*omega P-t = ((⌊t/omega P⌋:ℝ)-t/omega P)*omega P by
    rw [sub_mul,div_mul_cancel₀ _ h.ne'],abs_mul,abs_of_pos h]
  exact mul_le_of_le_one_left h.le (round_err _)

def budget (c : ℝ) := 2*c + 2*c^3

theorem budget_ge (hc : 0 ≤ c) : c ≤ budget c := by
  unfold budget
  linarith [show 0 ≤ c^3 by positivity]

theorem budget_double (hc : 0 ≤ c) : 2*c ≤ budget c :=
  le_add_of_nonneg_right (by positivity)

structure Near (c Z X m : ℝ) : Prop where
  ref : |X| ≤ c
  close : |m-X| ≤ c*Z

theorem Near.size (h : Near c Z X m) (hz : Z ≤ 1) : |m| ≤ 2*c := by
  have hc := (abs_nonneg _).trans h.ref
  have h1 := h.close.trans (mul_le_of_le_one_right hc hz)
  rw [two_mul]
  simpa only [sub_add_cancel] using (abs_add_le (m-X) X).trans (add_le_add h1 h.ref)

theorem Near.product (ha : Near c Z X m) (hb : Near c Z Y n) (hz : Z ≤ 1) :
    |m*n-X*Y| ≤ 3*c^2*Z := by
  have hc := (abs_nonneg _).trans ha.ref
  rw [show m*n-X*Y = (m-X)*n + X*(n-Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ha.close (hb.size hz) (abs_nonneg _) ((abs_nonneg _).trans ha.close))
    (mul_le_mul ha.ref hb.close (abs_nonneg _) hc)).trans ?_
  ring_nf
  exact le_rfl

structure Nearby (R K c Z X Y : ℝ) (p : Tone) : Prop where
  space : Near c Z X (p.m/(K*R))
  time : Near c Z Y (p.τ/K)

theorem Nearby.pair_error (hp : Nearby R K c Z X Y p) (hq : Nearby R K c Z U V q) (hz : Z ≤ 1) :
    |pair R p q / K^2 - (X*U-Y*V)| ≤ 6*c^2*Z := by
  have he : pair R p q / K^2 - (X*U-Y*V) =
      (p.m/(K*R)*(q.m/(K*R))-X*U)-(p.τ/K*(q.τ/K)-Y*V) := by
    unfold pair
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (hp.space.product hq.space hz)
    (hp.time.product hq.time hz)).trans ?_)
  ring_nf
  exact le_rfl

end Layers

end RobustWave
