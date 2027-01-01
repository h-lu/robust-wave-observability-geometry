module

public import Solution.DerivativeLists

/-! A scaled value, gradient and transposed second derivative measured with smooth moving directions. -/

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


def pack (g : Slot n → ℝ) : Site n := ∑ i, g i • basisST i
def assemble (a : Slot n → Slot n → ℝ) : Bend n :=
  ∑ i, (slot i).smulRight (pack (a i))

theorem pack_slot (g : Slot n → ℝ) (i : Slot n) : slot i (pack g) = g i := by
  simp [-Fintype.sum_option,pack,map_sum,slot_basis]

theorem assemble_basis (a : Slot n → Slot n → ℝ) (i : Slot n) :
    assemble a (basisST i) = pack (a i) := by
  simp [-Fintype.sum_option,assemble,slot_basis,ite_smul]

theorem slots {a b : Site n} (h : ∀ i, slot i a = slot i b) : a = b :=
  (components a).symm.trans ((Finset.sum_congr rfl (fun i _ ↦ congr_arg (· • basisST i)
    (h i))).trans (components b))

theorem columns {A B : Bend n}
    (h : ∀ i j, slot j (A (basisST i)) = slot j (B (basisST i))) : A = B := by
  apply ContinuousLinearMap.ext
  intro z
  rw [←components z,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,map_smul,slots (h i)]

theorem jet_ext {a b : Select.Jet n} (hv : a.1.1 = b.1.1)
    (hg : ∀ i, slot i a.1.2 = slot i b.1.2)
    (hh : ∀ i j, slot j (a.2 (basisST i)) = slot j (b.2 (basisST i))) : a = b :=
  Prod.ext (Prod.ext hv (slots hg)) (columns hh)

structure Frame (d n : ℕ) where
  vec : Slot n → Field d
  smooth : ∀ i, Sm (vec i)

namespace Frame
variable (A : Frame d n)

def first (f : Site d → ℝ) (z : Site d) := pack (fun i ↦ diff (A.vec i) f z)

def second (f : Site d → ℝ) (z : Site d) := assemble (n:=n)
  (fun i j ↦ diff (A.vec j) (diff (A.vec i) f) z)

def sample (l h : ℝ) (f : Site d → ℝ) (z : Site d) : Select.Jet n :=
  ((h*f z,(h*l) • A.first f z),(h*l^2) • A.second f z)

theorem first_eq (f : Site d → ℝ) (z : Site d) (i : Slot n) :
    slot i (A.first f z) = diff (A.vec i) f z := pack_slot _ _

theorem second_eq (f : Site d → ℝ) (z : Site d) (i : Slot n) :
    A.second f z (basisST i) = A.first (diff (A.vec i) f) z := assemble_basis _ _

theorem value (f : Site d → ℝ) (z : Site d) :
    (A.sample l h f z).1.1 = h*f z := rfl

theorem grad (f : Site d → ℝ) (z : Site d) (i : Slot n) :
    slot i (A.sample l h f z).1.2 = h*l*diff (A.vec i) f z := by
  rw [sample]; dsimp only
  rw [map_smul,A.first_eq,smul_eq_mul]

theorem bend (f : Site d → ℝ) (z : Site d) (i j : Slot n) :
    slot j ((A.sample l h f z).2 (basisST i)) = h*l^2*diff (A.vec j) (diff (A.vec i) f) z := by
  rw [sample]; dsimp only
  rw [smul_apply,map_smul,A.second_eq,A.first_eq,smul_eq_mul]

end Frame

end Rays.Measurement

end RobustWave
