module

public import Solution.OppositeTimes

/-! Propagation from nearby trace points controls the signed travels and the direct comparison location. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


def close (T : Tube d) (a b : Base d) (e : ℝ) :=
  b.1 = a.1 ∧ ‖T.back b - C.T.back a‖ ≤ e

theorem travels {σ : ℝ} {L : Lens B C.p C.o.2 C.v C.ρ σ} {T : Tube d}
    (h : Fit L T) : ∀ᶠ j in 𝓝 ((C.v,C.o),(C.v,C.o)), ∀ e : ℝ, C.close T j.1 j.2 e →
      ‖T.tracePoint j.2 - C.T.later j.1 j.2.2.1‖ ≤ e ∧
        |T.span j.2-C.T.span j.1| ≤ |j.2.2.1-j.1.2.1|+e := by
  filter_upwards [continuousAt_fst.eventually (C.forward.toFit.reset hB),
    continuousAt_snd.eventually (h.reset hB)] with ⟨a,b⟩ ha hb e he
  obtain ⟨hu,hh⟩ := he
  dsimp only at *
  have ht : |T.span b - (C.T.span a + (b.2.1-a.2.1))| ≤ e := by
    rw [show T.span b - (C.T.span a + (b.2.1-a.2.1)) =
      -((T.back b).1-(C.T.back a).1) by linarith only [ha.2.1,hb.2.1],abs_neg]
    simpa only [Real.norm_eq_abs,Prod.fst_sub] using!
      (norm_fst_le (T.back b-C.T.back a)).trans hh
  constructor
  · simp only [Tube.tracePoint,Tube.later,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,hu,sub_self,
      norm_zero,Real.norm_eq_abs,max_le_iff]
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] at hh
    exact ⟨⟨(abs_nonneg _).trans ht,hh⟩,ht⟩
  simpa only [show b.2.1 - a.2.1 + (T.span b - (C.T.span a + (b.2.1 - a.2.1))) =
    T.span b - C.T.span a by ring] using
    (abs_add_le (b.2.1-a.2.1) _).trans (add_le_add le_rfl ht)

theorem jump (hw : C.wall) :
    ∀ᶠ b in 𝓝 (C.v,C.o), C.F (C.T.flow (C.S.tracePoint b)) - C.F b.2 =
      C.rebate b * C.H b.2.2 := by
  have ht := (C.reverse.toFit.tends hB).fst_nhds
  filter_upwards [C.measure hB hw C.reverse.toFit,C.reverse.toFit.reset hB,
    ht.eventually C.forward.toFit.initial,ht.eventually C.reverse.toFit.initial,
    (C.rate_reg C.S).continuous.continuousAt.eventually_ne
      ((C.rate_at hB hw).2.trans_ne C.sine_ne)] with b he hb hf hg hn
  have h₁ := Vertical.sec_eq (C.cost_reg C.T) (C.S.tracePoint b).1 (C.S.tracePoint b).2
  have h₂ := Vertical.sec_eq (C.cost_reg C.S) (C.S.tracePoint b).1 (C.S.tracePoint b).2
  rw [Prod.mk.eta,cost,Function.comp_apply,Function.comp_apply,hf] at h₁
  rw [Prod.mk.eta,cost,Function.comp_apply,Function.comp_apply,hg,hb.1] at h₂
  rw [rebate,←he,div_mul_eq_mul_div,mul_left_comm _ (C.S.span b),←mul_assoc,
    mul_div_cancel_right₀ _ hn]
  change _ = (C.S.tracePoint b).2 * _
  simp only [mul_sub,cost,h₁,h₂]; ring

end Scene

end Rays

end RobustWave
