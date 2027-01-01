module

public import Solution.MeasuredConvergence

/-! Exact leading jets of the two real phases after arbitrary orthogonal restriction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Measurement

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer Select Lorentz.Repair
open Waves (Slot)
variable {n d : ℕ} {u v w : Site d → Site d} {f g a b : Site d → ℝ} {x y z : Site d}
  {l h r s : ℝ} {i j : Slot n}
local notation "slot" => Lorentz.Repair.entry
open Packet (word word_cons word_nil)
variable {m : ℕ} {w₀ : List (Site d)} {w₁ : List (Field d)}
open Waves Real
variable {ι : Type*} {μ : Filter ι} {D : ι → Beam d} {Z : ι → Site d}
    {T : Tube d} {F : Op d} {P : Mark d}


def angle (b : Bool) : ℝ := if b then -(Real.pi/2) else 0
def cycle (b : Bool) (n : ℕ) := Real.cos (angle b + n*(Real.pi/2))
def aim (b : Bool) (x : Site d) : Select.Jet d := if b then sine x else cosine x

theorem cycle_zero (b : Bool) : cycle b 0 = if b then 0 else 1 := by
  cases b <;> simp [cycle,angle]
theorem cycle_one (b : Bool) : cycle b 1 = if b then 1 else 0 := by
  cases b <;> simp [cycle,angle]
theorem cycle_two (b : Bool) : cycle b 2 = if b then 0 else -1 := by
  unfold cycle
  rw [Nat.cast_ofNat,show (2:ℝ)*(Real.pi/2)=Real.pi by ring,Real.cos_add_pi]
  cases b <;> simp [angle]

variable (E : Vec n →ₗᵢ[ℝ] Vec d) (b₀ : Bool) (p : Site d) (t : ℝ)

theorem aim_value : (Screen.trim E (aim b₀ (t • p))).1.1 = cycle b₀ 0 := by
  rw [cycle_zero]; cases b₀ <;> rfl

theorem aim_grad (i : Slot n) : slot i (Screen.trim E (aim b₀ (t • p))).1.2 =
    t * pairing p (Screen.up E (basisST i)) * cycle b₀ 1 := by
  rw [cycle_one,←Screen.down_pair,basis_pair]
  cases b₀
  · rw [ite_eq_right Bool.false_ne_true,mul_zero]
    change slot i (Screen.down E 0) = 0
    rw [map_zero,map_zero]
  rw [ite_eq_left rfl,mul_one]
  change slot i (Screen.down E (t • p)) = _
  rw [map_smul,map_smul,smul_eq_mul]

theorem aim_bend (i j : Slot n) :
    slot j ((Screen.trim E (aim b₀ (t • p))).2 (basisST i)) =
    t^2 * pairing p (Screen.up E (basisST i)) * pairing p (Screen.up E (basisST j)) *
      cycle b₀ 2 := by
  rw [cycle_two]
  cases b₀
  · rw [ite_eq_right Bool.false_ne_true]
    change slot j (Screen.down E ((-tensor (t • p) (t • p)) (Screen.up E (basisST i)))) = _
    rw [neg_apply,tensor_eval,←Screen.down_pair E p (basisST j),basis_pair,map_neg,
      map_smul,map_smul,map_neg,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      ←Screen.down_pair E (t • p),basis_pair,map_smul,map_smul,smul_eq_mul,
      ←Screen.down_pair E p,basis_pair]
    ring
  rw [ite_eq_left rfl,mul_zero]
  change slot j (Screen.down E ((0 : Bend d) (Screen.up E (basisST i)))) = 0
  rw [zero_apply,map_zero,map_zero]

end Rays.Measurement

end RobustWave
