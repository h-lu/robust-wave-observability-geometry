module

public import Solution.FrequencyChange

/-! Either sign of the nonzero diagonal symbol. One uniform estimate yields a complete rounded transition with the specified decrease. -/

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


theorem radius_half (hd : |d| = 1) (hw : w ≤ R/2) :
    ∀ t ∈ Icc (0:ℝ) w, R/2 ≤ R+d*t := by
  intro u hu
  have h : |d*u| = u := by rw [abs_mul,hd,one_mul,abs_of_nonneg hu.1]
  linarith only [hu.2,hw,h,neg_le_abs (d*u)]

theorem Jump.run (H : Jump D μ A k k' K K' e)
    (F : Size R w K e) (Q : Quality R K P c e) (hC : 2*D^2 ≤ c)
    (hd : |d| = 1) (hw : w ≤ c*e) (hw' : w ≤ R/2)
    (h1 : |X| ≤ D) (h2 : |Y| ≤ D) (h3 : |U| ≤ D) (h4 : |V| ≤ D)
    (hs : L.diag = 1) (hx : X^2-Y^2 = μ) (hy : U^2-V^2 = μ)
    (hm : X*U-Y*V = μ*L.cross) (hh : Supplied L (capacity c) ρ M) (hr : e ≤ ρ)
    (hb : K^2*(M*e) ≤ B) :
    Run R d P A B w (w*k) (rounded P R k (K*X) (K*Y))
      (rounded P (R+d*w) k' (K'*U) (K'*V)) := by
  have hst : |d*w| ≤ c*e := by rwa [abs_mul,hd,abs_of_pos F.width,one_mul]
  have ht := H.row_bound Q hC hst h1 h2 h3 h4 hs hx hy hm
  refine ⟨decrease w k k',decrease_ge F.width H.inc,_,F.transition
    (rounded_integral Q.period _ _ _ _) (rounded_integral Q.period _ _ _ _) hh ht hr
    (radius_half hd hw') ?_,le_rfl,fun _ ↦ shell_start _ _ _ _ F.width⟩
  change |k^2-K^2*μ*L.diag-A| + _ ≤ _
  rwa [hs,mul_one,H.old,sub_self,abs_zero,zero_add]

/-- The two ordinary regimes use the same irrational cross factor. -/
structure Axes (s t : ℝ) : Prop where
  side : 2 ≤ s
  time : 0 < t
  unit : t^2 = 1+s^2
  cross : Irrational (t^2+s^2)

namespace Axes

variable (T : Axes s t)

def symbol (T : Axes s t) : Symbol :=
  ⟨1,t^2+s^2,Or.inl ⟨rfl,T.cross⟩⟩

def limit (s : ℝ) := 4*(s+1)

include T

theorem s_pos : 0 < s := by linarith [T.side]
theorem t_le : t ≤ s+1 := by nlinarith [T.unit,T.side]
theorem d_ge : 1 ≤ limit s := by unfold limit; linarith [T.side]
theorem s_le : |s| ≤ limit s := by rw [abs_of_pos T.s_pos]; unfold limit; linarith [T.side]
theorem time_le : |t| ≤ limit s := by rw [abs_of_pos T.time]; unfold limit; linarith [T.t_le,T.side]

end Axes

end Layers

end RobustWave
