module

public import Solution.NormalSplit
public import TauCeti.Analysis.Sobolev.Wkp.SmoothDensity

/-! Antisymmetrization and return to the original chart as a continuous operator on the full second order space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open TauCeti TopologicalSpace
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "N" => WithLp 2 (ℝ × Vec m)
local notation "H" => normalHalfSpace (E := Vec m) 0


variable (m) in
def flipJoin : V ≃ₗᵢ[ℝ] N :=
  (normalJoin m).symm.trans (normalLinearReflection (Vec m))

local notation "G" => Wkp (volume : Measure N) ⊤ 2 2
local notation "D" => Wkp (volume : Measure V) ⊤ 2 2

theorem topAE {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}
    {p : E → Prop} (h : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), p x) : ∀ᵐ x ∂μ, p x := by
  simpa only [Opens.coe_top,Measure.restrict_univ] using h

def pullGlobal (e : V ≃ₗᵢ[ℝ] N) : G ≃ₗᵢ[ℝ] D :=
  Wkp.compLinearIsometryEquiv e.measurePreserving (U := ⊤) (W := ⊤) rfl 2

theorem pullGlobal_value (e : V ≃ₗᵢ[ℝ] N) (u : G) :
    Wkp.value 2 (pullGlobal e u) =ᵐ[volume] (fun x ↦ Wkp.value 2 u (e x)) := by
  simpa only [pullGlobal,Opens.coe_top,Measure.restrict_univ] using
    Wkp.value_compLinearIsometryEquiv_ae e.measurePreserving (U := ⊤) (W := ⊤) rfl 2 u

variable (m) in
def oddPull : G →L[ℝ] D :=
  (2:ℝ)⁻¹ • ((pullGlobal (normalJoin m).symm).toLinearIsometry.toContinuousLinearMap -
    (pullGlobal (flipJoin m)).toLinearIsometry.toContinuousLinearMap)

def oddRep (f : N → ℝ) (x : V) : ℝ :=
  (2:ℝ)⁻¹ * (f ((normalJoin m).symm x) - f (flipJoin m x))

theorem oddRep_cont {f : N → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (oddRep f) :=
  contDiff_const.mul ((hf.comp (normalJoin m).symm.toContinuousLinearEquiv.contDiff).sub
    (hf.comp (flipJoin m).toContinuousLinearEquiv.contDiff))

theorem oddRep_vanish (f : N → ℝ) (x : V) (hx : x 0 = 0) : oddRep f x = 0 := by
  have h : flipJoin m x = (normalJoin m).symm x := normalLinear_fixed hx
  rw [oddRep,h,sub_self,mul_zero]

theorem oddPull_value (w : G) :
    Wkp.value 2 (oddPull m w) =ᵐ[volume] oddRep (Wkp.value 2 w) := by
  let a := pullGlobal (normalJoin m).symm w
  let b := pullGlobal (flipJoin m) w
  change Wkp.value 2 ((2:ℝ)⁻¹ • (a - b)) =ᵐ[volume] _
  rw [Wkp.value_smul,Wkp.value_sub]
  have h := Lp.coeFn_smul (2:ℝ)⁻¹ (Wkp.value 2 a - Wkp.value 2 b)
  have h' := Lp.coeFn_sub (Wkp.value 2 a) (Wkp.value 2 b)
  filter_upwards [topAE h,topAE h',pullGlobal_value (normalJoin m).symm w,
    pullGlobal_value (flipJoin m) w] with x h₁ h₂ h₃ h₄
  simp only [h₁,Pi.smul_apply,h₂,Pi.sub_apply,a,b,h₃,h₄,smul_eq_mul,oddRep]

end RobustWave
