module

public import Solution.Rounded

/-! Normalized phase errors including the change in interface radius. The tolerance can be epsilon or epsilon squared. -/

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


structure Quality (R K P c Z : ℝ) : Prop where
  cap : 1 ≤ c
  radius : 0 < R
  radial : R⁻¹ ≤ c
  freq : 0 < K
  period : 0 < P
  unit : omega P ≤ c
  fine : K⁻¹ ≤ Z
  small : Z ≤ 1

namespace Quality
variable (H : Quality R K P c Z)
include H

theorem nz : 0 < Z := (inv_pos.mpr H.freq).trans_le H.fine
theorem nc : 0 < c := one_pos.trans_le H.cap

theorem space (h : Near c Z X (m/K)) (hs : |s-R| ≤ c*Z) (k t : ℝ) :
    Near (budget c) Z X ((rounded P s k m t).m / (K*R)) := by
  have hc := H.nc
  have hR := H.radius
  have hK := H.freq
  let p := rounded P s k m t
  refine ⟨h.ref.trans (budget_ge hc.le),?_⟩
  have e : p.m / (K*R)-X =
      (p.m-s*m)*K⁻¹*R⁻¹ + ((s-R)*(m/K)*R⁻¹ + (m/K-X)) := by
    field_simp
    ring
  change |p.m/(K*R)-X| ≤ _
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  simp only [abs_mul,abs_inv,abs_of_pos hR,abs_of_pos hK]
  have a := mul_le_mul (round_m P s k m t) H.fine (inv_pos.mpr hK).le zero_le_one
  have b := mul_le_mul hs (h.size H.small) (abs_nonneg _) ((abs_nonneg _).trans hs)
  have h1 := mul_le_mul a H.radial (inv_pos.mpr hR).le (by have := H.nz; positivity)
  have h2 := mul_le_mul b H.radial (inv_pos.mpr hR).le (by have := H.nz; positivity)
  refine (add_le_add h1 (add_le_add h2 h.close)).trans ?_
  unfold budget
  ring_nf
  exact le_rfl

theorem time (h : Near c Z Y (t/K)) (s k m : ℝ) :
    Near (budget c) Z Y ((rounded P s k m t).τ / K) := by
  have hc := H.nc
  have hK := H.freq
  have ht := (round_t H.period s k m t).trans H.unit
  refine ⟨h.ref.trans (budget_ge hc.le),?_⟩
  apply (abs_sub_le _ (t/K) _).trans
  rw [← sub_div,div_eq_mul_inv,abs_mul,abs_inv,abs_of_pos hK]
  have e := mul_le_mul ht H.fine (inv_pos.mpr hK).le hc.le
  apply (add_le_add e h.close).trans
  rw [← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right (budget_double hc.le) H.nz.le

theorem both (hm : Near c Z X (m/K)) (ht : Near c Z Y (t/K))
    (hs : |s-R| ≤ c*Z) (k : ℝ) : Nearby R K (budget c) Z X Y (rounded P s k m t) :=
  ⟨H.space hm hs k t,H.time ht s k m⟩

theorem initial (hX : |X| ≤ c) (hY : |Y| ≤ c) (k : ℝ) :
    Nearby R K (budget c) Z X Y (rounded P R k (K*X) (K*Y)) := by
  have hk := H.freq
  have h0 := mul_nonneg H.nc.le H.nz.le
  exact H.both ⟨hX,by rwa [mul_div_cancel_left₀ _ hk.ne',sub_self,abs_zero]⟩
    ⟨hY,by rwa [mul_div_cancel_left₀ _ hk.ne',sub_self,abs_zero]⟩
    (by rwa [sub_self,abs_zero]) _

end Quality

end Layers

end RobustWave
