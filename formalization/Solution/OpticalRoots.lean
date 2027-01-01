module

public import Solution.StreamVariation

/-! The two local spatial unit directions with a prescribed tangential covector. -/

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

variable {a a₀ c : Phase d} {z : View d} {ρ : Vec d → ℝ}
open scoped Classical
variable {l : Vec d →L[ℝ] ℝ} {σ : ℝ}


namespace Optics

section
variable (B : Body d X) (p : X) (ρ : Vec d → ℝ) (x : Vec d) (l : Vec d →L[ℝ] ℝ)

def component := l (unitOut B p ρ x)
def rad := 1 - l (sharp B p x l) + (component B p ρ x l)^2
def direction (σ : ℝ) := sharp B p x l +
  (σ * Real.sqrt (rad B p ρ x l) - component B p ρ x l) • unitOut B p ρ x
end

variable [IsManifold (Iₑ d) ∞ X]

theorem raise_lower (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target) (v : Vec d) :
    sharp B p x (gForm B p x v) = v :=
  gForm_ext B hx fun _ ↦ sharp_apply B hx _ _

theorem normal_apply (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (ρ : Vec d → ℝ) (v : Vec d) : gForm B p x (unitOut B p ρ x) v =
      (normalScale B p ρ x)⁻¹ * fderiv ℝ ρ x v := by
  rw [unitOut,chartGrad,map_smul,smul_apply,sharp_apply B hx,smul_eq_mul]

theorem normal_one (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (hr : fderiv ℝ ρ x ≠ 0) :
    gForm B p x (unitOut B p ρ x) (unitOut B p ρ x) = 1 := by
  have hh : unitOut B p ρ x = toUnit B p x (chartGrad B p ρ x) := by
    rw [unitOut,normalScale_form B hx,toUnit]
  rw [hh]
  exact toUnit_unit B hx (sharp_nonzero B hx hr)

theorem component_dir (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (hr : fderiv ℝ ρ x ≠ 0) (l : Vec d →L[ℝ] ℝ) (σ : ℝ) :
    gForm B p x (direction B p ρ x l σ) (unitOut B p ρ x) =
      σ * Real.sqrt (rad B p ρ x l) := by
  rw [direction,map_add,add_apply,map_smul,smul_apply,
    smul_eq_mul,normal_one B hx hr,sharp_apply B hx,component]
  ring

theorem incidence (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (hr : fderiv ℝ ρ x ≠ 0) (l : Vec d →L[ℝ] ℝ) (σ : ℝ) :
    fderiv ℝ ρ x (direction B p ρ x l σ) =
      normalScale B p ρ x * (σ * Real.sqrt (rad B p ρ x l)) := by
  rw [←component_dir B hx hr,gForm_symm,normal_apply B hx,
    mul_inv_cancel_left₀ (normalScale_pos B hx hr).ne']

theorem tangent (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (hv : fderiv ℝ ρ x v = 0) (l : Vec d →L[ℝ] ℝ) (σ : ℝ) :
    gForm B p x (direction B p ρ x l σ) v = l v := by
  rw [direction,map_add,add_apply,map_smul,smul_apply,
    sharp_apply B hx,normal_apply B hx,hv,mul_zero,smul_zero,add_zero]

theorem unit (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (hr : fderiv ℝ ρ x ≠ 0) (hl : 0 < rad B p ρ x l) (hs : σ^2=1) :
    gForm B p x (direction B p ρ x l σ) (direction B p ρ x l σ) = 1 := by
  let a := σ * Real.sqrt (rad B p ρ x l)
  have he : a^2 = rad B p ρ x l := by unfold a; rw [mul_pow,hs,one_mul,Real.sq_sqrt hl.le]
  unfold direction
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,normal_one B hx hr,gForm_symm B p x (unitOut B p ρ x) (sharp B p x l),
    sharp_apply B hx]
  change l (sharp B p x l) + _ + _ = _
  change a^2 = 1 - l (sharp B p x l) + component B p ρ x l ^2 at he
  unfold component a at *
  linear_combination he

end Optics

end Rays

end RobustWave
