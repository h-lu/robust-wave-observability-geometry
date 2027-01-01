module

public import Solution.FastRay

/-! A group of columns at a band center. The common tube contains all the supports, even though the group velocities differ. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront
structure Station (P : Region d) where
  J : ℝ
  c : Flat d
  band : P.band J c
  outer : P.r/100 ≤ ‖c.2-P.p‖

namespace Station
variable (S : Station P)

def dir := (P.ray S.c S.band.1.1 S.band.1.2 S.outer).choose
theorem unit : ‖S.dir‖ = 1 := (P.ray S.c S.band.1.1 S.band.1.2 S.outer).choose_spec.1
theorem rise {s : ℝ} (ht : |s| ≤ P.τ) :
    P.h S.c + P.α*s^2 ≤ P.h (S.c+s • (1,S.dir)) :=
  (P.ray S.c S.band.1.1 S.band.1.2 S.outer).choose_spec.2 s ht
theorem one : 1 ≤ S.J := S.band.2.1
theorem pos : 0 < S.J := S.band.pos

def dt (z : Flat d) := z.1-S.c.1
def line (z : Flat d) := S.c + S.dt z • (1,S.dir)

theorem dist_line (z : Flat d) : dist (S.line z) S.c = |S.dt z| := by
  simp [line,dist_eq_norm,norm_smul,Prod.norm_def,S.unit]

theorem dt_le (z : Flat d) : |S.dt z| ≤ dist z S.c := by
  rw [Prod.dist_eq,Real.dist_eq]
  exact le_max_left ..

variable (Q : Batch P)
def K := Q.width S.J
def span := P.τ/S.J
def meshStep := 1/(10*S.K Q)

theorem span_pos : 0 < S.span := div_pos P.short_pos S.pos
theorem span_le : S.span ≤ 1 := S.band.dur
theorem span_time : S.span ≤ P.τ := div_le_self P.short_pos.le S.one

theorem high : 4 ≤ S.K Q := Q.width_high S.one
theorem Kpos : 0 < S.K Q := Q.width_pos S.one
theorem K1 : 1 ≤ S.K Q := by linarith [S.high Q]
theorem mass : |Q.N| ≤ S.K Q := by rw [abs_of_pos Q.Npos]; exact Q.width_mass S.one
theorem narrow : 50/S.K Q ≤ S.span := Q.width_short S.one
theorem step_pos : 0 < S.meshStep Q := by have := S.Kpos Q; unfold meshStep; positivity

def pencil : Pencil d where
  v := S.dir
  unit := S.unit
  dim := P.dim
  r := 1/(100*S.K Q)
  step := by
    have := S.high Q
    constructor
    · exact one_div_pos.mpr (by linarith)
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  l := S.K Q ^ 4
  high := one_le_pow₀ (S.K1 Q)
  N := Q.N

def wave (i : ToneIndex d) := (S.pencil Q).tone i
def driftV (i : ToneIndex d) := speed (S.wave Q i)
def profileAt (i : ToneIndex d) := place (S.K Q) (S.driftV Q i) S.c

theorem bound (i : ToneIndex d) : ‖S.driftV Q i‖ ≤ 1 := speed_norm .. 
theorem follows (i : ToneIndex d) : dist (S.driftV Q i) S.dir ≤ 2/S.K Q :=
  speed_dist (C := S.pencil Q) (S.K1 Q) rfl (S.mass Q) rfl i
theorem frequency (i : ToneIndex d) : S.K Q ^ 4 ≤ -(S.wave Q i).1 := by
  change (S.pencil Q).l ≤ -(-(S.pencil Q).freq i.2)
  rw [neg_neg]
  exact (long_bounds _ _).1.trans ((S.pencil Q).le_freq _)

theorem wave_bound (i : ToneIndex d) : ‖S.wave Q i‖ ≤ 2*S.K Q^4 + Q.N := by
  rw [wave,phase_norm]
  let C := S.pencil Q
  have h₁ : 0 < C.length i.2 := zero_lt_one.trans_le (C.long _)
  have h₂ : 0 < C.N := Q.Npos
  have hh : C.freq i.2 ≤ C.length i.2 + C.N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [C.dispersion]; nlinarith
  exact hh.trans (add_le_add (long_bounds C i.2).2 le_rfl)

def tube (z : Flat d) := |S.dt z| ≤ S.span ∧ dist z (S.line z) ≤ 50/S.K Q

def onRay (i : ToneIndex d) (z : Flat d) :=
  |S.dt z| ≤ S.span ∧ ‖(S.profileAt Q i z).2.2‖ ≤ 1

end Station

end Packet

end RobustWave
