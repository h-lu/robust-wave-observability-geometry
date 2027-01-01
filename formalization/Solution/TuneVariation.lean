module

public import Solution.SignalTune

/-! Continuous dependence of the trial rows and the shifted Laplacian through zero scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Tune

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Measurement Select Lorentz.Repair
open Waves (Slot)
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Directions d m} {P : Model d} {l h N t : ℝ}
variable (U : Tune d) (l : ℝ) (x : Vec d)


theorem base_vary : Vary 2 (fun z : ℝ × V ↦ (U.test z.1 z.2).f) := by
  change ContDiff ℝ 2 (fun z : (ℝ × V) × V ↦ U.base z.1.1 z.1.2 z.2)
  simp only [base,phase,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply]
  fun_prop
theorem rate_vary : Vary 1 (fun z : ℝ × V ↦ (U.test z.1 z.2).g) := by
  change ContDiff ℝ 1 (fun z : (ℝ × V) × V ↦ U.rate z.1.1 z.1.2 z.2)
  simp only [rate,phase,Pi.sub_apply,Pi.smul_apply]
  fun_prop

theorem rows (L : Directions d m) :
    Continuous (fun z : ℝ × V ↦ L.long (U.test z.1 z.2).f z.2) ∧
    Continuous (fun z : ℝ × V ↦ L.short (U.test z.1 z.2).g z.2) :=
  ⟨(L.long_cont U.base_vary).comp (continuous_id.prodMk continuous_snd),
    (L.short_cont U.rate_vary).comp (continuous_id.prodMk continuous_snd)⟩

theorem standard_cont (P : Model d) (L : Directions d m) :
    Continuous (fun z : ℝ × V ↦ (standardSensor L z.2 P).input (U.test z.1 z.2)) :=
  (U.rows (standard d)).1.prodMk (U.rows (standard d)).2
theorem top_cont (P : Model d) :
    Continuous (fun z : ℝ × V ↦ -P.op (U.test z.1 z.2).f z.2) :=
  (((U.base_vary.act (k:=0) P).cont).comp (continuous_id.prodMk continuous_snd)).neg

def wallInput (L : Directions d m) (z : ℝ × V) : Trace m :=
  ((L.long (U.test z.1 z.2).f z.2,U.c*U.τ^2),L.short (U.test z.1 z.2).g z.2)
theorem wall_cont (L : Directions d m) : Continuous (U.wallInput L) :=
  ((U.rows L).1.prodMk continuous_const).prodMk (U.rows L).2

theorem base_zero : (U.test 0 x).f = (-(U.c/2)) • (U.phase x * U.phase x) := by
  change U.base 0 x = _
  ext1
  simp [base]

end Recovery.Tune

end RobustWave
