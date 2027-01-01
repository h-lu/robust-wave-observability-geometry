module

public import Solution.RadialReflection

/-! Mirrored halves meet with a common mode of zero radial rate. In the physical radial variable the trial cylinder is supported between L and 7L. -/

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

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


def join (u v : Cyl → ℝ) (x : Cyl) :=
  if 0 ≤ x.1 then u x else v (reflect x)

theorem join_left (hx : x.1 < 0) (u v : Cyl → ℝ) : join u v =ᶠ[𝓝 x] v ∘ reflect := by
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact ite_eq_right (not_le.mpr hy)

theorem join_repeat (hu : Repeats P u) (hv : Repeats P v) : Repeats P (join u v) := by
  intro i j x
  have he : (x+period P i j).1 = x.1 := by simp [period]
  have hh : v (reflect (x+period P i j)) = v (reflect x) := repeat_reflect hv i j x
  simp only [join,he,hu i j _,hh]

structure Annulus (P A B L M T D : ℝ) (p : Tone) (u : Cyl → ℝ) : Prop where
  reg : ContDiff ℝ ∞ u
  repeats : Repeats P u
  ctrl : Controlled p (M*T)
  center : ∀ x : Cyl, |x.1-4*L| < L/T/4 → u x = Real.cos (p.phase x)
  off : ∀ x : Cyl, x.1 ∉ Ioo L (7*L) → u x = 0
  error : ∀ x : Cyl, x.1 ∈ Icc L (7*L) →
    Approx x.1 A B (Real.exp (-(L/4*T)) * (D*T^2)) u x

namespace Half
variable (U : Half (4*L₀) 1 P A B L₀ T D p u) (V : Half (4*L₀) (-1) P A B L₀ T D p v)
    (h₀ : p.k = 0) (hL : 0 < L₀) (hT : 1 ≤ T)
include U V h₀

theorem join_center (hx : |x.1| < L₀/T/4) : join u v x = Real.cos (p.phase x) := by
  obtain ⟨h1,h2⟩ := abs_lt.mp hx
  unfold join
  split
  · rw [U.center _ h2]
    simp [Tone.model,h₀]
  · rw [V.center _ (show (reflect x).1 < _ by change -x.1 < _; linarith)]
    simp [Tone.model,h₀,Tone.phase,reflect]

include hL hT

theorem join_right (hx : 0 ≤ x.1) : join u v =ᶠ[𝓝 x] u := by
  have ht : 0 < T := by linarith
  have h : -(L₀/T/4) < x.1 := lt_of_lt_of_le (neg_neg_of_pos (by positivity)) hx
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with y hy
  unfold join
  split
  · rfl
  next h' =>
    change -(L₀/T/4) < y.1 at hy
    have hs : 0 < L₀/T/4 := by positivity
    rw [V.center _ (show (reflect y).1 < _ by change -y.1 < _; linarith),
      U.center _ (by linarith)]
    simp [Tone.model,h₀,Tone.phase,reflect]

theorem join_reg : Sm (join u v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases le_or_gt 0 x.1 with h|h
  · exact U.reg.contDiffAt.congr_of_eventuallyEq (U.join_right V h₀ hL hT h)
  · exact (V.reg.comp (reflect_carries er).1).contDiffAt.congr_of_eventuallyEq (join_left h u v)

theorem joined_error (x : Cyl) (h : L₀ ≤ 4*L₀+x.1) :
    Approx (4*L₀+x.1) A B (Real.exp (-(L₀/4*T)) * (D*T^2)) (join u v) x := by
  rcases le_or_gt 0 x.1 with hx|hx
  · have t := U.error x hx (by simpa using h)
    rw [one_mul] at t
    exact t.congr (U.join_right V h₀ hL hT hx)
  · have he : 4*L₀ + -1*(reflect x).1 = 4*L₀ + x.1 := by simp [reflect]
    have t := V.error (reflect x) (neg_nonneg.mpr hx.le) (by rwa [he])
    rw [he] at t
    exact (t.reflect V.reg).congr (join_left hx _ _)

theorem annulus (hc : Controlled p (M*T)) :
    Annulus P A B L₀ M T D p (rebase (4*L₀) 0 (join u v)) := by
  have hj := U.join_reg V h₀ hL hT
  refine ⟨rebase_reg hj _ _,rebase_period (join_repeat U.repeats V.repeats) _ _,hc,
    fun x hx ↦ ?_,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · simpa only [rebase,Pi.mul_apply,Function.comp_apply,neg_zero,Real.exp_zero,one_mul] using!
      (U.join_center V h₀ (x := move (4*L₀) x) hx)
  · simp only [rebase,Pi.mul_apply,Function.comp_apply,neg_zero,Real.exp_zero,one_mul]
    unfold join
    split
    next h =>
      apply U.off
      change 0 ≤ x.1-4*L₀ at h
      change 3*L₀ ≤ x.1-4*L₀
      exact le_of_not_gt (fun hs ↦ hx ⟨by linarith,by linarith⟩)
    next h =>
      apply V.off
      change ¬ 0 ≤ x.1-4*L₀ at h
      change 3*L₀ ≤ -(x.1-4*L₀)
      exact le_of_not_gt (fun hs ↦ hx ⟨by linarith,by linarith⟩)
  · have he : 4*L₀+(move (4*L₀) x).1 = x.1 := by simp [move]
    obtain ⟨V,hV,h⟩ := U.joined_error V h₀ hL hT (move (4*L₀) x) (by rw [he]; exact hx.1)
    rw [he] at h
    refine ⟨V,hV,?_⟩
    rw [rebase_op hj]
    simpa only [rebase,Pi.mul_apply,Function.comp_apply,neg_zero,Real.exp_zero,one_mul] using h

end Half

end Layers

end RobustWave
