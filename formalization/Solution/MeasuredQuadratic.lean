module

public import Solution.MeasuredLinear

/-! The contracted moving-frame second derivative differentiates the Lorentz square exactly. -/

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
namespace Frame
variable (A : Frame d n)


def square (f : Site d → ℝ) (z : Site d) := form (A.first f z) (A.first f z)

theorem square_fun (f : Site d → ℝ) :
    A.square f = (∑ i : Fin n, diff (A.vec (some i)) f * diff (A.vec (some i)) f) -
      diff (A.vec none) f * diff (A.vec none) f := by
  have h₁ (z) : (A.first f z).1 = diff (A.vec none) f z := A.first_eq f z none
  have h₂ (z i) : (A.first f z).2 i = diff (A.vec (some i)) f z := A.first_eq f z (some i)
  funext z
  simp [square,form,h₁]
  rw [EuclideanSpace.norm_sq_eq]
  simp [h₂,pow_two]

theorem square_reg (hf : Sm f) : Sm (A.square f) := by
  rw [A.square_fun]
  exact (sm_sum fun _ _ ↦ (diff_reg (A.smooth _) hf).mul (diff_reg (A.smooth _) hf)).sub
    ((diff_reg (A.smooth _) hf).mul (diff_reg (A.smooth _) hf))

theorem action (f : Site d → ℝ) (x : Site n) (z : Site d) (i : Slot n) :
    slot i (A.second f z x) =
      ∑ j, slot j x * diff (A.vec i) (diff (A.vec j) f) z := by
  conv_lhs => rw [←components x]
  simp only [map_sum,map_smul,A.second_eq,A.first_eq,smul_eq_mul]

theorem derivative (hf : Sm f) (z : Site d) :
    A.first (A.square f) z = (2:ℝ) • A.second f z (flipT (A.first f z)) := by
  have hm (i : Slot n) := diff_reg (A.smooth i) hf
  have hs (i : Fin n) (_ : i ∈ Finset.univ) : Sm (diff (A.vec (some i)) f * diff (A.vec (some i)) f) :=
    (hm (some i)).mul (hm (some i))
  apply slots
  intro i
  have ht : Sm (diff (A.vec none) f * diff (A.vec none) f) := (hm none).mul (hm none)
  rw [A.first_eq,A.square_fun,diff_sub _ (sm_sum hs) ht,
    diff_sum _ hs,map_smul,A.action,Fintype.sum_option,smul_eq_mul]
  have h₁ : slot none (flipT (A.first f z)) = -diff (A.vec none) f z :=
    congr_arg Neg.neg (A.first_eq f z none)
  have h₂ (j) : slot (some j) (flipT (A.first f z)) = diff (A.vec (some j)) f z :=
    A.first_eq f z (some j)
  simp only [h₁,h₂,Pi.sub_apply,Finset.sum_apply,diff_mul _ (hm _) (hm _),
    Pi.mul_apply,Pi.ofNat_apply,←two_mul,←Finset.mul_sum]
  ring

theorem q_eq (hf : Sm f) (z : Site d) :
    (reading (A.sample l h f z)).q = (h^2*l^3) • A.first (A.square f) z := by
  rw [A.derivative hf]
  change (2:ℝ) • ((h*l^2) • A.second f z) (flipT ((h*l) • A.first f z)) = _
  rw [flip_smul,smul_apply,map_smul,smul_smul,smul_smul,smul_smul]
  congr 1; ring

theorem Q_eq (f : Site d → ℝ) (z : Site d) :
    (reading (A.sample l h f z)).Q = (h*l)^2 * A.square f z := by
  rw [pow_two]
  exact form_mul _ _ _ _

end Frame

end Rays.Measurement

end RobustWave
