module

public import Solution.PhysicalRow

/-! A finite oriented segment of the radial construction, with exact agreement in open neighborhoods of the ends and a pointwise real potential in the requested band. -/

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


def Fits (r A B : ℝ) (u : Cyl → ℝ) (x : Cyl) : Prop :=
  ∃ V : ℝ, op r u x = V*u x ∧ |V-A| ≤ B

structure Segment (R d P A B w l : ℝ) (p q : Tone) (u : Cyl → ℝ) : Prop where
  pos : 0 < w
  smooth : ContDiff ℝ ∞ u
  period : Repeats P u
  eqn : ∀ x : Cyl, x.1 ∈ Icc (0:ℝ) w → Fits (R+d*x.1) A B u x
  start : ∃ t : ℝ, 0 < t ∧ ∀ x : Cyl, x.1 < t → u x = p.model 0 0 x
  stop : ∃ t : ℝ, 0 < t ∧ ∀ x : Cyl, w-t < x.1 → u x = q.model l w x

def Run (R d P A B w l : ℝ) (p q : Tone) (core : ℝ := w) :=
  ∃ D ≥ l, ∃ u, Segment R d P A B w D p q u ∧ core ≤ w ∧
    ∀ x : Cyl, x.1 < core/4 → u x = p.model 0 0 x

theorem Run.lower {D core : ℝ} (hr : Run R d P A B w l p q core) (hd : D ≤ l) :
    Run R d P A B w D p q core := by
  obtain ⟨t,ht,h⟩ := hr
  exact ⟨t,hd.trans ht,h⟩

theorem Size.transition (H : Size R w K e) (hp : p.Integral P) (hq : q.Integral P)
    (hs : Supplied L c ρ M) (ha : row L R d w K e μ p q ∈ Rows L c) (he : e ≤ ρ)
    (hr : ∀ t ∈ Icc (0:ℝ) w, R/2 ≤ R+d*t)
    (hB : |p.k^2-K^2*μ*L.diag-A| + K^2*(M*e) ≤ B) :
    Segment R d P A B w (decrease w p.k q.k) p q (shell L (row L R d w K e μ p q) w p q) := by
  let a := row L R d w K e μ p q
  have ht (x : Cyl) (hx : x.1 ∈ Icc 0 w) :=
    shell_estimate (H.rates L d μ p q) (H.pairings (hr _ hx) L μ p q) hs ha H.eps he hx
  have hw := H.width
  refine ⟨hw,?_,shell_repeats hp hq _ _ _,?_,⟨w/4,by positivity,fun _ ↦ shell_start _ _ _ _ hw⟩,
    ⟨w/4,by positivity,fun x hx ↦ shell_end _ _ _ _ hw (by linarith)⟩⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x.1 ∈ Icc (0:ℝ) w
    · exact (ht x h).1
    have hh : x.1 < 0 ∨ w < x.1 := by by_contra! e; exact h e
    rcases hh with h|h
    · apply (p.model_smooth 0 0).contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually
        (gt_mem_nhds (show x.1 < w/4 by linarith))] with y hy
      exact shell_start _ _ _ _ hw hy
    · apply (q.model_smooth (decrease w p.k q.k) w).contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually
        (lt_mem_nhds (show 3*w/4 < x.1 by linarith))] with y hy
      exact shell_end _ _ _ _ hw hy
  · intro x hx
    obtain ⟨_,V,hV,hV'⟩ := ht x hx
    refine ⟨V,hV,?_⟩
    change |V - K^2*((p.k/K)^2 - μ*L.diag)| ≤ K^2*(M*e) at hV'
    have hk := H.freq
    rw [show K^2*((p.k/K)^2 - μ*L.diag) = p.k^2-K^2*μ*L.diag by field_simp] at hV'
    apply (abs_sub_le _ (p.k^2-K^2*μ*L.diag) _).trans
    linarith only [hV',hB]

end Layers

end RobustWave
