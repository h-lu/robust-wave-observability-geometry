module

public import Solution.TuneDisplay
public import Solution.QuarterJet

/-! Identification of the zero-scale display with a restricted real light jet. -/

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


theorem level_zero (L : Directions d m) (i j) :
    U.level 0 x L (-(U.c*U.τ^2)) i j = -U.c*U.line x L i*U.line x L j := by
  cases i <;> cases j <;> simp only [level,line] <;> ring

theorem light {D : Vec m →ₗᵢ[ℝ] V} {w : Flat d} {b : Bool}
    (hc : U.c = cycle b 0) (hs : U.s = cycle b 1)
    (ht : U.τ = w.1) (hh : ∀ i, U.cov (L.D i x) = ⟪w.2,D (axis i)⟫) :
    U.display L (0,x,-(U.c*U.τ^2)) = Screen.trim D (aim b w) := by
  have he (i) : pairing w (Screen.up D (basisST i)) = U.line x L i := by
    cases i with
    | none =>
      change w.1*1 + ⟪w.2,D 0⟫ = U.τ
      simp [ht]
    | some i =>
      change w.1*0 + ⟪w.2,D (axis i)⟫ = U.cov (L.D i x)
      simp [hh]
  have hz : cycle b 2 = -U.c := by rw [hc,cycle_two,cycle_zero];cases b <;> simp
  have hv := aim_value D b w 1
  have hg := aim_grad D b w 1
  have ha := aim_bend D b w 1
  simp only [one_smul,one_pow,one_mul,he,hz] at hv hg ha
  apply jet_ext
  · exact hc.trans hv.symm
  · intro i
    rw [hg]; dsimp only [display]
    rw [pack_slot,hs,mul_comm]
  intro i j
  rw [ha];dsimp only [display]
  rw [assemble_basis,pack_slot,U.level_zero]
  ring

end Recovery.Tune

end RobustWave
