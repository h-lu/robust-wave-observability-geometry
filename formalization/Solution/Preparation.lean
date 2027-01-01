module

public import Solution.PrepStep

/-! A complete positive-band initialization on either side of a central radius, from zero radial decay through the change of angular signature. -/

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

theorem shift_lower (hd : |d| = 1) (h : r+c ≤ R) (ha : 0 ≤ A) (hb : A ≤ c) :
    r ≤ R + d*A := by
  have hu : |d*A| = A := by rw [abs_mul,hd,one_mul,abs_of_nonneg ha]
  linarith only [h,hb,hu,neg_le_abs (d*A)]

theorem shift_radius (d R w : ℝ) (i : ℕ) :
    R + d*((i:ℝ)*w) + d*w = R + d*(((i+1:ℕ):ℝ)*w) := by push_cast; ring

theorem pre_segment (H : S.Ready Q L₀) (hR : r+L₀ ≤ R) (hd : |d| = 1) :
    Run R d P (Q^2) (η*Q^2) (S.N*S.preWidth Q) 0 (S.preTone R Q 0)
      (incoming S.s S.t P (R+d*(S.N*S.preWidth Q)) Q) (S.preWidth Q) := by
  let f (i : ℕ) := S.preTone (R+d*(i*S.preWidth Q)) Q i
  have hw := S.pw_pos H.pos
  have hs (i : ℕ) (hi : i < S.N) :
      Run (R+d*(i*S.preWidth Q)) d P (Q^2) (η*Q^2) (S.preWidth Q) 0 (f i) (f (i+1)) := by
    have he : (i:ℝ)*S.preWidth Q ≤ S.N*S.preWidth Q := by gcongr
    have he' : (i:ℝ)*S.preWidth Q ≤ L₀ :=
      he.trans ((le_add_of_nonneg_right (S.cw_pos H.pos).le).trans H.length)
    have hh := S.pre_step H (shift_lower hd hR (by positivity) he') hd hi
    rw [shift_radius] at hh
    exact hh
  have ha := Run.chain S.count f (fun _ ↦ 0) hs
  simpa only [f,Nat.cast_zero,zero_mul,mul_zero,add_zero,Finset.sum_const_zero,S.pre_end _ H.pos]
    using ha

theorem prepare (H : S.Ready Q L₀) (hR : r+L₀ ≤ R) (hd : |d| = 1) :
    Run R d P (Q^2) (η*Q^2) (S.preLength Q) 0 (S.preTone R Q 0)
      (outgoing S.s S.t P (R+d*S.preLength Q) Q) (S.preWidth Q) := by
  have h := shift_lower hd hR (mul_pos S.n_pos (S.pw_pos H.pos)).le
    ((le_add_of_nonneg_right (S.cw_pos H.pos).le).trans H.length)
  have H' := (S.pre_segment H hR hd).append (H.switch S h hd)
  rw [add_zero,add_assoc R,← mul_add] at H'
  exact H'

end Settings
end Layers

end RobustWave
