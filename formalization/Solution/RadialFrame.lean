module

public import Solution.TransverseUnit

/-! Radial and transverse coordinates at each endpoint of a nontrivial short segment. -/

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


def nx (A : Flight B p x) (a : Phase d) := (A.len a)⁻¹ • A.startV a
def ny (A : Flight B p x) (a : Phase d) := (A.len a)⁻¹ • A.endV a
def fx (A : Flight B p x) (a : Phase d) := gForm B p a.1 (A.nx a)
def fy (A : Flight B p x) (a : Phase d) := gForm B p a.2 (A.ny a)
def tranX (A : Flight B p x) (a : Phase d) (v : Vec d) := v - A.fx a v • A.nx a
def tranY (A : Flight B p x) (a : Phase d) (w : Vec d) := w - A.fy a w • A.ny a

def Regular (A : Flight B p x) (a : Phase d) : Prop := A.ValidPair a ∧ 0 < A.len a

theorem Regular.left (h : A.Regular a) : A.startV a = A.len a • A.nx a :=
  (smul_inv_smul₀ h.2.ne' _).symm

theorem Regular.right (h : A.Regular a) : A.endV a = A.len a • A.ny a :=
  (smul_inv_smul₀ h.2.ne' _).symm

variable [IsManifold (Iₑ d) ∞ X]

theorem Regular.nx (h : A.Regular a) : gForm B p a.1 (A.nx a) (A.nx a) = 1 := by
  rw [Flight.nx,map_smul (gForm B p a.1),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    h.1.close.start_energy,←h.1.close.len_sq,←mul_assoc,←sq,inv_pow,inv_mul_cancel₀
      (pow_ne_zero _ h.2.ne')]

theorem Regular.transverse_x (h : A.Regular a) (hv : gForm B p a.1 v v = 1) :
    A.fx a (A.tranX a v) = 0 ∧
    gForm B p a.1 (A.tranX a v) (A.tranX a v) = 1 - A.fx a v ^ 2 :=
  sub_component h.nx hv (gForm_symm _ _ _ _ _)

variable (hB : Admissible B)
include hB

theorem Regular.ny (h : A.Regular a) : gForm B p a.2 (A.ny a) (A.ny a) = 1 := by
  rw [Flight.ny,map_smul (gForm B p a.2),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    h.1.close.end_energy hB,←h.1.close.len_sq,←mul_assoc,←sq,inv_pow,inv_mul_cancel₀
      (pow_ne_zero _ h.2.ne')]

theorem Regular.transverse_y (h : A.Regular a) (hw : gForm B p a.2 w w = 1) :
    A.fy a (A.tranY a w) = 0 ∧
    gForm B p a.2 (A.tranY a w) (A.tranY a w) = 1 - A.fy a w ^ 2 :=
  sub_component (h.ny hB) hw (gForm_symm _ _ _ _ _)

theorem Regular.move_normal (h : A.Regular a) : A.move a (A.nx a) = A.ny a := by
  rw [Flight.nx,map_smul,h.1.move_radial hB,Flight.ny]

theorem Regular.move_linear (h : A.Regular a) (v : Vec d) :
    A.fy a (A.move a v) = A.fx a v := by
  rw [fy,fx,Flight.nx,Flight.ny,map_smul (gForm B p a.2),map_smul (gForm B p a.1),
    smul_apply,smul_apply,h.1.move_inner hB]

theorem Regular.first (h : A.Regular a) (v : Vec d) :
    A.firstBlock a (A.nx a) v = A.fx a v := by
  rw [fx,Flight.nx,map_smul,map_smul,smul_apply,smul_apply,h.1.first_row hB]

theorem Regular.last (h : A.Regular a) (v : Vec d) :
    A.lastBlock a (A.ny a) v = A.fy a v := by
  rw [fy,Flight.ny,map_smul,map_smul,smul_apply,smul_apply,h.1.last_row hB]

end Flight

end Rays

end RobustWave
