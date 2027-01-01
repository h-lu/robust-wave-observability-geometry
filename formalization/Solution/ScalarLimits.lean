module

public import Solution.EllipseData
public import Solution.GridGame

/-! Compactness and elementary continuity for parameters in the strict comparison. -/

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


theorem uniform {Y : Type*} [TopologicalSpace Y] {D : Set Y} {P : ι → Y → Prop}
    (hd : IsCompact D)
    (h : ∀ μ : Ultrafilter ι, ↑μ ≤ m₀ → ∀ y : ι → Y, ∀ x ∈ D, (∀ᶠ i in μ, y i ∈ D) →
      Tendsto y μ (𝓝 x) → ∀ᶠ i in μ, P i (y i)) :
    ∀ᶠ i in m₀, ∀ x ∈ D, P i x := by
  apply Packet.all_ultra
  intro μ hm
  rcases μ.em (fun i ↦ ∀ x ∈ D, P i x) with hh|hh
  · exact hh
  push Not at hh
  obtain ⟨f,hf⟩ := Game.pick hh
  have hf' := hf.mono fun _ he ↦ he.1
  obtain ⟨x,hx,ht⟩ := Game.compact_limit hd hf'
  obtain ⟨i,hi,hj⟩ := (hf.and (h μ hm f x hx hf' ht)).exists
  exact (hi.2 hj).elim

theorem rad_lim (he : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a)) :
    Tendsto (fun i ↦ rad (E' i) (a' i)) m₀ (𝓝 (rad E a)) :=
  ((ha.pow 2).add ((tendsto_const_nhds.sub (ha.pow 2)).mul he)).sqrt

theorem ratio_lim (he : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a)) (hn : 0 < rad E a) :
    Tendsto (fun i ↦ ratio (E' i) (a' i)) m₀ (𝓝 (ratio E a)) :=
  he.div ((rad_lim he ha).pow 2) (sq_pos_of_pos hn).ne'

theorem ax_lim (he : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a)) (hn : 0 < rad E a) :
    Tendsto (fun i ↦ ax (E' i) (a' i)) m₀ (𝓝 (ax E a)) :=
  ha.div (rad_lim he ha) hn.ne'

theorem side_lim (ha : Tendsto a' m₀ (𝓝 a)) :
    Tendsto (fun i ↦ side (a' i)) m₀ (𝓝 (side a)) :=
  (tendsto_const_nhds.sub (ha.pow 2)).sqrt

theorem angle_lim (he : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a))
    (hb : Tendsto B' m₀ (𝓝 B)) (hc : Tendsto c' m₀ (𝓝 c)) (hg : Tendsto g' m₀ (𝓝 g))
    (hn : 0 < rad E a) :
    Tendsto (fun i ↦ angle (E' i) (a' i) (B' i) (c' i) (g' i)) m₀ (𝓝 (angle E a B c g)) :=
  ((ha.mul hc).add ((rad_lim he ha).mul hg)).add
    (((tendsto_const_nhds.sub (ha.pow 2)).mul (he.div (rad_lim he ha) hn.ne')).mul hb)

theorem mixed_lim (he : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a))
    (hb : Tendsto B' m₀ (𝓝 B)) (hc : Tendsto c' m₀ (𝓝 c)) (hg : Tendsto g' m₀ (𝓝 g))
    (hn : 0 < rad E a) :
    Tendsto (fun i ↦ mixed (E' i) (a' i) (B' i) (c' i) (g' i)) m₀
      (𝓝 (mixed E a B c g)) :=
  hc.add ((ax_lim he ha hn).mul (((tendsto_const_nhds.sub he).mul hg).sub
    (((tendsto_const_nhds.add ((rad_lim he ha).pow 2)).mul (ratio_lim he ha hn)).mul hb)))

theorem expense_lim (C : ℝ) (hh : Tendsto H' m₀ (𝓝 H)) (hj : Tendsto j' m₀ (𝓝 j))
    (hs : Tendsto S' m₀ (𝓝 S)) (hl : Tendsto l' m₀ (𝓝 l))
    (hu : Tendsto u' m₀ (𝓝 u)) (hz : Tendsto z' m₀ (𝓝 z)) (hn : 0 < j) :
    Tendsto (fun i ↦ expense C (H' i) (j' i) (S' i) (l' i) (u' i) (z' i))
      m₀ (𝓝 (expense C H j S l u z)) :=
  (((hz.sub (hu.mul hs)).div hj hn.ne').pow 2).add
    ((tendsto_const_nhds.mul (hh.pow 2)).mul (((hl.mul hu).pow 2).add (hz.pow 2)))

theorem principal_lim (K : ℝ) (hh : Tendsto H' m₀ (𝓝 H)) (hq : Tendsto q' m₀ (𝓝 q))
    (hb : Tendsto B' m₀ (𝓝 B)) :
    Tendsto (fun i ↦ principal K (H' i) (q' i) (B' i)) m₀ (𝓝 (principal K H q B)) :=
  ((tendsto_const_nhds.mul hh).pow 2).add ((hq.mul hb).pow 2)

end Profile

end RobustWave
