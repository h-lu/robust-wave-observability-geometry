module

public import Solution.JoinLayers

/-! Concatenate any positive finite number of equal-width transitions, with a lower bound on the sum of the radial decreases. -/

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


theorem Run.chain {n : ℕ} (hn : 0 < n) (f : ℕ → Tone) (h : ℕ → ℝ)
    (hr : ∀ i < n, Run (R+d*(i*w)) d P A B w (h i) (f i) (f (i+1))) :
    Run R d P A B (n*w) (∑ i ∈ Finset.range n, h i) (f 0) (f n) w := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      simpa [Run] using hr 0 (by decide)
    · have hp := ih (by omega) (fun i hi ↦ hr _ (by omega))
      rw [Nat.cast_succ,add_mul,one_mul,Finset.sum_range_succ]
      exact hp.append (hr n (by omega))

theorem Run.arithmetic {n : ℕ} (hn : 0 < n) (f : ℕ → Tone) (L₀ : ℝ)
    (hr : ∀ i < n, Run (R+d*(i*w)) d P A B w (L₀*i) (f i) (f (i+1))) :
    Run R d P A B (n*w) (L₀*n*(n-1:ℝ)/2) (f 0) (f n) w := by
  have h := Run.chain hn f (fun i ↦ L₀*i) hr
  have hs : (∑ i ∈ Finset.range n, L₀*(i:ℝ)) = L₀*n*(n-1:ℝ)/2 := by
    clear h hr hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      ring
  rwa [hs] at h

end Layers

end RobustWave
