module

public import Solution.CarrierDerivative

/-! Represent both the field and its normalized defect by smooth functions of bounded variables. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}
open Packet (word word_nil word_cons word_reg)
variable {η : ℝ} {J : Circle d} {F G : State d} {w : List (Site d)}


def harm (m : ℕ) (q : Knobs) := q.1 * cos (m * (Real.pi/2)) - q.2 * sin (m * (Real.pi/2))
def part (m : ℕ) : State d := fun J ↦ J.1^m * (T.amp m J.2.2 * harm m J.2.1)
def whole (m : ℕ) : State d := ∑ j ∈ Finset.range (m+1), T.part j
def rem (m : ℕ) : State d := fun J ↦ harm m J.2.1 * T.res (T.amp m) J.2.2

theorem harm_angle (m : ℕ) (q : ℝ) : harm m (angle q) = cos (q + m * (Real.pi/2)) :=
  (cos_add ..).symm

theorem harm_reg (m : ℕ) : Sm (harm m) :=
  (contDiff_fst.mul contDiff_const).sub (contDiff_snd.mul contDiff_const)

theorem part_reg (m : ℕ) : Sm (T.part m) :=
  (contDiff_fst.pow _).mul (((T.amp_reg m).comp contDiff_snd.snd).mul
    ((harm_reg m).comp contDiff_snd.fst))

theorem whole_reg (m : ℕ) : Sm (T.whole m) := Select.sm_sum fun _ _ ↦ T.part_reg _

theorem rem_reg (m : ℕ) : Sm (T.rem m) :=
  ((harm_reg m).comp contDiff_snd.fst).mul
    ((T.res_reg (T.amp_reg m)).comp contDiff_snd.snd)

theorem whole_roll (p : Knobs) (ξ : Vec d) (y₀ : Site d) (l q η : ℝ) (m : ℕ) :
    T.field p ξ y₀ l q η m = T.whole m ∘ T.roll p ξ y₀ l q η := by
  ext z
  simp only [field,series,whole,Finset.sum_apply,Function.comp_apply,part,roll,harm_angle,
    coeffs,lift,tone,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]

theorem whole_zero (m : ℕ) (Y : Env d) (q : ℝ) :
    T.whole m (0,angle q,Y) = T.amp 0 Y * cos q := by
  unfold whole
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [part,harm_angle]
  · intro j _ hj
    simp [part,zero_pow hj]

variable {T}
theorem Good.rem_roll (hg : T.Good ξ z u) (hp : p.1 ≠ 0) (hv : T.pot (p,z) = p.1^2 * V z)
    (hc : η*l*p.1^2 = 1) (y₀ : Site d) (q : ℝ) (m : ℕ) :
    T.op.defect V (T.field p ξ y₀ l q η m) z =
      (η^m * p.1⁻¹^2) * T.rem m (T.roll p ξ y₀ l q η z) := by
  rw [hg.defect hp hv hc,rem,roll,harm_angle,mul_assoc (η^m * p.1⁻¹^2)]
  rfl

end Tube

end Rays.Waves

end RobustWave
