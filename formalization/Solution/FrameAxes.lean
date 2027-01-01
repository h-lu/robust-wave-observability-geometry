module

public import Solution.MeasuredQuadratic

/-! The moving measurement directions for the full space and its tangent planes. -/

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

namespace Ortho
variable {n : ℕ} {ρ : Vec d → ℝ} {G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
  {U : Fin n → Vec d} {V : Fin n → Vec d → Vec d}
open Layer Measurement Lorentz.Repair
open Select (form pairing)
variable (A : Basis B p x ρ) (E : Vec n →ₗᵢ[ℝ] Vec d)
variable {a b : ℝ × X → ℝ} {f g : Site d → ℝ} {z : Site d} {z₀ : ℝ × X}


def Basis.push (v : Site d) (z : Site d) : Site d := (v.1,A.F z.2 v.2)

theorem Basis.push_reg (v : Site d) : Sm (A.push v) :=
  contDiff_const.prodMk ((A.reg.comp contDiff_snd).clm_apply contDiff_const)

def Basis.measure : Measurement.Frame d n where
  vec i := A.push (Select.Screen.up E (basisST i))
  smooth _ := A.push_reg _

def Basis.normal := A.push (0,A.axis.normal)
def Basis.full := A.measure (LinearIsometry.id : Vec d →ₗᵢ[ℝ] Vec d)
def Basis.face := A.measure A.axis.axes

theorem Basis.time (f : Site d → ℝ) (z : Site d) :
    ((A.measure E).first f z).1 = δ (1,0) f z := by
  have he : (A.measure E).vec none z = (1,0) := by
    change ((1:ℝ),A.F z.2 (E 0)) = _
    rw [map_zero,map_zero]
  change Lorentz.Repair.entry (n:=n) none ((A.measure E).first f z) = _
  rw [Measurement.Frame.first_eq,Measurement.diff,he]

def spatial (f : Site d → ℝ) (z : Site d) :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))

theorem Basis.space (f : Site d → ℝ) (z : Site d) :
    ((A.measure E).first f z).2 =
      ContinuousLinearMap.adjoint E.toContinuousLinearMap (read (A.F z.2) (spatial f z)) := by
  ext i
  have h := ContinuousLinearMap.adjoint_inner_left E.toContinuousLinearMap (RobustWave.axis i)
    (read (A.F z.2) (spatial f z))
  rw [dual] at h
  rw [show ((A.measure E).first f z).2 i = _ from
    (A.measure E).first_eq f z (some i)]
  simp [RobustWave.axis,EuclideanSpace.inner_single_right] at h
  exact h.symm

theorem Basis.all_space (f : Site d → ℝ) (z : Site d) :
    (A.full.first f z).2 = read (A.F z.2) (spatial f z) := by
  ext i
  exact A.full.first_eq f z (some i)

theorem Basis.pair (f : Site d → ℝ) (z : Site d) (v : Site n) :
    pairing ((A.measure E).first f z) v =
      δ (A.push (Select.Screen.up E v) z) f z := by
  rw [pairing,A.time,A.space,ContinuousLinearMap.adjoint_inner_left,dual]
  change fderiv ℝ f z (1,0) * v.1 + fderiv ℝ f z (0,A.F z.2 (E v.2)) = _
  rw [mul_comm,←smul_eq_mul,←map_smul,←map_add,Prod.smul_mk,Prod.mk_add_mk]
  simp only [smul_zero,smul_eq_mul,mul_one,add_zero,zero_add]
  rfl

theorem Basis.split (f g : Site d → ℝ) (z : Site d) :
    form (A.full.first f z) (A.full.first g z) =
      form (A.face.first f z) (A.face.first g z) + diff A.normal f z * diff A.normal g z := by
  have he (f : Site d → ℝ) :
      ⟪A.axis.normal, read (A.F z.2) (spatial f z)⟫ = diff A.normal f z := by
    rw [real_inner_comm,dual]
    rfl
  unfold form
  rw [A.all_space,A.all_space,A.axis.inner,he,he]
  unfold Basis.full Basis.face
  rw [A.time,A.time,A.time,A.time,A.space,A.space]
  ring

end Ortho

end Rays

end RobustWave
