module

public import Solution.NormalMap

/-! Existence of smooth normal and foot coordinates, computed from the original metric at a weak wall. -/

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


variable {ρ σ : Vec d → ℝ} {q : X} {b : Vec d × ℝ}

def reverse (A : Flight B p x) (ρ : Vec d → ℝ) (y : Vec d) :=
  Classical.epsilon (Reverses (A.collarMap ρ) (y,0))

variable [IsManifold (Iₑ d) ∞ X]

theorem unit_positive (hb : Boundary B p ρ y) : 0 < fderiv ℝ ρ y (unitOut B p ρ y) := by
  rw [unitOut,map_smul,smul_eq_mul]
  exact mul_pos (inv_pos.mpr (normalScale_pos B hb.1 hb.2.2.2.1)) (sharp_pos B hb.1 hb.2.2.2.1)

variable (hB : Admissible B)
include hB

theorem Prepared.normal_df (h : A.Prepared y) (hb : Boundary B p ρ y) (b : Vec d × ℝ) :
    fderiv ℝ (A.alongNormal ρ) (y,0) b = b.1 + b.2 • unitOut B p ρ y := by
  have hr := hB.unit_reg hb.1 hb.2.1.contDiffAt hb.2.2.2.1
  have hu : SmAt (shoot B p ρ) (y,0) := contDiffAt_fst.prodMk
    (contDiffAt_snd.smul (hr.comp (y,(0:ℝ)) (f:=Prod.fst) contDiffAt_fst))
  have hs := (hu.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hasFDerivAt_const (1:ℝ) (y,(0:ℝ)))
  have he := DFunLike.congr_fun ((A.pos_reg.differentiable (by simp) _).hasFDerivAt.comp _
    hs).fderiv b
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,shoot_df hB hb,zero_apply,
    show shoot B p ρ (y,0) = (y,0) by simp [shoot]] at he
  have hh := h.center.pos_origin hB (zero_le_one : (0:ℝ) ≤ 1) (b.1,b.2 • unitOut B p ρ y)
  rw [one_smul] at hh
  exact he.trans hh

theorem Prepared.collar_df (h : A.Prepared y) (hb : Boundary B p ρ y) (b : Vec d × ℝ) :
    fderiv ℝ (A.collarMap ρ) (y,0) b =
      (b.1 + b.2 • unitOut B p ρ y, fderiv ℝ ρ y b.1) := by
  have hd := (A.normal_reg (b:=(y,0)) hB hb.1 hb.2.1 hb.2.2.2.1).differentiableAt (by simp)
  have he := (hb.2.1.differentiable (by simp) y).hasFDerivAt.comp (y,(0:ℝ))
    (ContinuousLinearMap.fst ℝ (Vec d) ℝ).hasFDerivAt
  rw [←h.normal_df hB hb]
  exact DFunLike.congr_fun (hd.hasFDerivAt.prodMk he).fderiv b

theorem Prepared.reverse_spec (h : A.Prepared y) (hb : Boundary B p ρ y) :
    Reverses (A.collarMap ρ) (y,0) (A.reverse ρ y) := by
  apply Classical.epsilon_spec
  apply inverse (A.collar_reg hB hb)
  let L := (fderiv ℝ (A.collarMap ρ) (y,0)).toLinearMap
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨v,s⟩ hv
    change fderiv ℝ (A.collarMap ρ) (y,0) (v,s) = 0 at hv
    simp only [h.collar_df hB hb,Prod.mk_eq_zero] at hv
    have he := congr_arg (fderiv ℝ ρ y) hv.1
    rw [map_add,hv.2,zero_add,map_smul,smul_eq_mul,map_zero] at he
    have hz := (mul_eq_zero.mp he).resolve_right (unit_positive hb).ne'
    exact Prod.ext (by simpa [hz] using hv.1) hz
  exact ⟨hinj,(LinearMap.injective_iff_surjective (f:=L)).mp hinj⟩

end Flight

end Rays

end RobustWave
