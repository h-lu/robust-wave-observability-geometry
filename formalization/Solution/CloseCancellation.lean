module

public import Solution.StrictPerturbation

/-! Rationalization of the transverse loss for the comparison localized in both time and space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}

variable {ι : Type*} {m₀ : Filter ι} {μ : Ultrafilter ι}
  {a' b' c' d' e' f' g' h' j' k' l' n' q' r' s' t' u' v' w' x' y' z' : ι → ℝ}
  {A' B' C' D' E' G' H' K' L' P' Q' R' S' W' Z' : ι → ℝ}


def closeTerm (E a B : ℝ) := -2*a*rad E a - (1-a^2)*E*B
def closeSq (E a B : ℝ) := 1 + ratio E a * closeTerm E a B * B
def closeZ (E a B : ℝ) := √(closeSq E a B)
def closeCost (E a B L Z : ℝ) :=
  (closeTerm E a B/(Z+1) + ax E a*(1+rad E a^2))*L

theorem close_angle (he : 0 < E) (ha : a ∈ J 1) (hb : 0 < closeSq E a B) :
    angle E a B 1 0 ^2+(1-a^2)*closeZ E a B^2 = 1 := by
  rw [angle,closeZ,sq_sqrt hb.le,closeSq,closeTerm,ratio]
  have hn := rad_pos he ha
  field_simp
  ring

theorem close_difference (he : 0 < E) (ha : a ∈ J 1) (hb : 0 < closeSq E a (H*L)) :
    (closeZ E a (H*L) - 1*mixed E a (H*L) 1 0) / ratio E a =
      H * closeCost E a (H*L) L (closeZ E a (H*L)) := by
  let Z := closeZ E a (H*L)
  have hz : 0 < Z+1 := add_pos (sqrt_pos.mpr hb) zero_lt_one
  have hZ : (Z-1)*(Z+1) = ratio E a * closeTerm E a (H*L) * (H*L) := by
    unfold Z
    rw [mul_comm,←sq_sub_sq,closeZ,sq_sqrt hb.le,closeSq]
    ring
  rw [div_eq_iff (ratio_pos he ha).ne',mixed,closeCost]
  have hh := (eq_div_iff hz.ne').mpr hZ
  unfold Z at hh
  linear_combination hh

theorem closeCost_zero (he : 0 < E) (ha : a ∈ J 1) (L : ℝ) :
    closeCost E a 0 L 1 = ax E a*L := by
  rw [closeCost,closeTerm,ax]
  have hn := rad_pos he ha
  field_simp
  ring

theorem fullSpeed_close (he : 0 < E) (ha : a ∈ J 1) :
    fullSpeed E a (mixed E a 0 1 0) 1 = 1 := by
  rw [fullSpeed,mixed,rad_sq he ha]
  ring

theorem closeSq_lim (hE : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a))
    (hb : Tendsto B' m₀ (𝓝 B)) (hn : 0 < rad E a) :
    Tendsto (fun i ↦ closeSq (E' i) (a' i) (B' i)) m₀ (𝓝 (closeSq E a B)) :=
  tendsto_const_nhds.add (((ratio_lim hE ha hn).mul
    ((((tendsto_const_nhds.mul ha).mul (rad_lim hE ha))).sub
      (((tendsto_const_nhds.sub (ha.pow 2)).mul hE).mul hb))).mul hb)

end Profile

end RobustWave
