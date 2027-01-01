module

public import Solution.MetricBounds
public import Solution.RadialDefects

/-! Squared distance, coordinate chord comparison, and vanishing only on the diagonal. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


def len (A : Flight B p x) (a : Phase d) := Real.sqrt (2 * A.action a)
theorem len_nonneg (A : Flight B p x) (a : Phase d) : 0 ≤ A.len a := Real.sqrt_nonneg _

theorem Prepared.action_zero (h : A.Prepared y) : A.action (y,y) = 0 := by
  simp [action,h.aim,kinetic]
theorem Prepared.len_zero (h : A.Prepared y) : A.len (y,y) = 0 := by
  simp [len,h.action_zero]

theorem Close.ne (h : A.Close a) (he : a.1 ≠ a.2) : A.startV a ≠ 0 := by
  intro hv
  have ha : A.aim a = (a.1,0) := Prod.ext h.fst hv
  have hg := h.1
  have hh := h.eq
  rw [ha] at hg hh
  rw [hg.diagonal] at hh
  exact he (congr_arg Prod.snd hh)

variable [IsManifold (Iₑ d) ∞ X]
theorem Close.len_sq (h : A.Close a) : A.len a ^2 = 2 * A.action a := by
  rw [len,Real.sq_sqrt]
  rw [←h.start_energy]
  by_cases he : A.startV a = 0
  · simp [he]
  exact (gForm_pos B h.sources.1 he).le

theorem Close.len_pos (h : A.Close a) (he : a.1 ≠ a.2) : 0 < A.len a :=
  Real.sqrt_pos.mpr (h.start_energy ▸ gForm_pos B h.sources.1 (h.ne he))

variable (hB : Admissible B)
include hB

omit [IsManifold (Iₑ d) ∞ X] in
theorem Close.len_cont (h : A.Close a) : ContinuousAt A.len a :=
  (continuousAt_const.mul (h.reg hB).continuousAt).sqrt

omit [IsManifold (Iₑ d) ∞ X] in
theorem Close.len_reg (h : A.Close a) (hl : 0 < A.len a) : SmAt A.len a :=
  (contDiffAt_const.mul (h.reg hB)).sqrt (Real.sqrt_pos.mp hl).ne'

theorem Prepared.chord_sq (h : A.Prepared y) :
    ∃ K > (0:ℝ), ∀ᶠ a in 𝓝 (y,y), ‖a.2-a.1‖^2 ≤ K * A.len a ^2 := by
  obtain ⟨K,hk,he⟩ := h.chord
  obtain ⟨C,hc,hg⟩ := local_lower hB (p:=p) (x:=y) h.1.start
  refine ⟨K^2 * C,by positivity,?_⟩
  filter_upwards [he,h.2.2,continuousAt_fst.eventually hg] with a ha hd hb
  rw [hd.len_sq,←hd.start_energy,mul_assoc]
  exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _))

end Flight

end Rays

end RobustWave
