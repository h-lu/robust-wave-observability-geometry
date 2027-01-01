module

public import Solution.CloseCancellation

/-! Strict transverse comparison, including endpoint limits, for the close-time profile. -/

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


theorem close_reference (he : 0 < E) (ha : a ∈ J 1) (hh : 0 < H) (hz : 0 < closeSq E a (H*L))
    (hc : closeCost E a (H*L) L (closeZ E a (H*L))^2 +
      C * (fullSpeed E a (mixed E a (H*L) 1 0) (closeZ E a (H*L))^2 + closeZ E a (H*L)^2) <
      K^2+(ax E a*L)^2) :
    Reference C K H E a (H*L) 1 0 (closeZ E a (H*L)) := by
  refine ⟨sqrt_pos.mpr hz,close_angle he ha hz,?_⟩
  rw [expense,close_difference he ha hz,principal]
  convert mul_lt_mul_of_pos_left hc (sq_pos_of_pos hh) using 1 <;> ring

theorem close_base (hk : 2*C < K^2) (hh : Tendsto H' m₀ (𝓝 0)) (hp : ∀ᶠ i in m₀, 0 < H' i)
    (hE : Tendsto E' m₀ (𝓝 E)) (he : 0 < E) (ha : Tendsto a' m₀ (𝓝 a))
    (ha' : a ∈ J 1) (ha₁ : ∀ᶠ i in m₀, a' i ∈ J 1) (hl : Tendsto L' m₀ (𝓝 L)) :
    ∀ᶠ i in m₀, Reference C K (H' i) (E' i) (a' i) (H' i*L' i) 1 0
      (closeZ (E' i) (a' i) (H' i*L' i)) := by
  have hn := rad_pos he ha'
  have hb : Tendsto (fun i ↦ H' i*L' i) m₀ (𝓝 0) := by simpa using hh.mul hl
  have hz₀ := closeSq_lim hE ha hb hn
  rw [show closeSq E a 0 = 1 by simp [closeSq]] at hz₀
  have hz := hz₀.sqrt
  rw [Real.sqrt_one] at hz
  have hs := mixed_lim hE ha hb (tendsto_const_nhds (x:=(1:ℝ)))
    (tendsto_const_nhds (x:=(0:ℝ))) hn
  have hv := fullSpeed_lim hE ha hs hz
  rw [fullSpeed_close he ha'] at hv
  have hq := ax_lim hE ha hn
  have ht : Tendsto (fun i ↦ closeTerm (E' i) (a' i) (H' i * L' i)) m₀
      (𝓝 (closeTerm E a 0)) := ((tendsto_const_nhds.mul ha).mul (rad_lim hE ha)).sub
        (((tendsto_const_nhds.sub (ha.pow 2)).mul hE).mul hb)
  have hcost : Tendsto (fun i ↦ closeCost (E' i) (a' i) (H' i*L' i) (L' i)
      (closeZ (E' i) (a' i) (H' i*L' i))) m₀ (𝓝 (closeCost E a 0 L 1)) :=
    ((ht.div (hz.add tendsto_const_nhds) (by norm_num)).add
      (hq.mul (tendsto_const_nhds.add ((rad_lim hE ha).pow 2)))).mul hl
  rw [closeCost_zero he ha'] at hcost
  have hlt := ((hcost.pow 2).add ((tendsto_const_nhds (x:=C)).mul
    ((hv.pow 2).add (hz.pow 2)))).eventually_lt
    ((tendsto_const_nhds (x:=K^2)).add ((hq.mul hl).pow 2)) (by linarith)
  filter_upwards [hE.eventually (lt_mem_nhds he),ha₁,hp,hz₀.eventually
    (lt_mem_nhds zero_lt_one),hlt] with i hei hai hpi hzi hi
  exact close_reference hei hai hpi hzi hi

end Profile

end RobustWave
