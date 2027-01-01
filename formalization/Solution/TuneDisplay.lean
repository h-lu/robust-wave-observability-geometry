module

public import Solution.TuneMetric

/-! Continuous formulas for the normalized jet including the first derivatives of the frame. -/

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


variable (L : Directions d m)
def line : Slot m → ℝ
  | none => U.τ
  | some i => U.cov (L.D i x)

def level (h : ℝ) : Slot m → Slot m → ℝ
  | none,none => h
  | none,some i | some i,none => -(U.c*U.τ*U.cov (L.D i x))
  | some i,some j => -(U.c*U.cov (L.D i x)*U.cov (L.D j x)) +
      U.s*l*U.cov (fderiv ℝ (L.D i) x (L.D j x))

def display (z : ℝ × V × ℝ) : Select.Jet m :=
  ((U.c,pack (fun i ↦ U.s*U.line z.2.1 L i)),assemble (U.level z.1 z.2.1 L z.2.2))

theorem display_cont : Continuous (U.display L) := by
  have hl (i) : Continuous (fun x ↦ U.line x L i) := by
    cases i
    · exact continuous_const
    exact U.cov.continuous.comp (L.reg _).continuous
  have ht (i j) : Continuous (fun z : ℝ × V × ℝ ↦ U.level z.1 z.2.1 L z.2.2 i j) := by
    have hs (i) := (L.reg i).continuous
    have hd (i) := (L.reg i).continuous_fderiv (by simp)
    cases i <;> cases j <;> simp only [level] <;> fun_prop
  unfold display assemble pack
  have hc := U.cov.continuous
  fun_prop

theorem read_eq {L : Directions d m} (S : Sensor L x E) (N a : ℝ) (hl : l ≠ 0) :
    S.read N l (U.test l x,a) =
      U.display L (l,x,S.top (U.test l x) - (N*l)^2*U.c + a) := by
  apply jet_ext
  · rw [Sensor.val];dsimp only [display]
    rw [U.value]
    field_simp
  · intro i
    rw [Sensor.grad];dsimp only [display]
    rw [pack_slot]
    cases i with
    | none =>
      rw [Sensor.slope,line,U.velocity]
      field_simp
    | some i =>
      rw [Sensor.slope,line,Directions.act,U.slope]
      field_simp
  intro i j
  rw [Sensor.bend];dsimp only [display]
  rw [assemble_basis,pack_slot]
  cases i <;> cases j <;> simp only [Sensor.curve,level,U.curved,U.value]
  · ring
  · exact U.mixed _ _ _
  exact U.mixed _ _ _

end Recovery.Tune

end RobustWave
