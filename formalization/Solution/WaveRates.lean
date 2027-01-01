module

public import Solution.CountRates

/-! Estimates on the full side field for arbitrary choices of the coefficients in the unit cube. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool}

open StarFront
namespace Test
variable (h : Test T Q)
include h

variable {u : ι → Coeff P} (hu : ∀ᶠ i in R.l, u i ∈ cube (Index P))
    (hv : Grade W 1 c (fun i ↦ (Q i).side (T.atPt i)))
include hu hv

omit h hv in
theorem coeff (j : ι → Index P) : Poly R (fun i ↦ u i (j i)) := by
  apply Poly.bdd (C:=1)
  filter_upwards [hu] with i hi
  have he := in_cube.mp hi (j i)
  rw [abs_of_nonneg he.1]
  exact he.2

theorem waves : Jets T 1 c (fun i ↦ (Q i).waves (u i)) := by
  apply Jets.congr (F:=fun i ↦ ∑ j ∈ (Q i).keys (T.atPt i), u i j • (Q i).atom j)
  · apply moving_jets h.keys_card (fun i j ↦ contDiff_const.smul ((Q i).atom_reg j))
    intro j
    have hg := (var_const T (coeff hu j)).mul (h.column hv (fun i ↦ (j i).1) (fun i ↦ (j i).2))
    rw [zero_add,Bool.false_or] at hg
    exact hg
  · exact h.active.mono fun i hi ↦ ((Q i).wave_expansion (u i) hi.2).symm

theorem waves_error {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω) :
    Jets T 1 true (fun i ↦ kg Ω (Q i).N ((Q i).waves (u i))) := by
  let F := fun i j ↦ u i j • kg Ω (Q i).N ((Q i).atom j)
  apply Jets.congr (F:=fun i ↦ ∑ j ∈ (Q i).keys (T.atPt i), F i j)
  · apply moving_jets h.keys_card (fun i j ↦ contDiff_const.smul (kg_reg ((Q i).atom_reg j) Ω _))
    intro j
    have hg := (var_const T (coeff hu j)).mul
      (h.residual hv hΩ (fun i ↦ (j i).1) (fun i ↦ (j i).2))
    rw [zero_add,Bool.false_or] at hg
    exact hg
  · filter_upwards [h.active] with i hi
    apply EventuallyEq.symm
    apply (kg_congr Ω _ ((Q i).wave_expansion (u i) hi.2)).trans
    apply EventuallyEq.of_eq
    rw [kg_sum _ _ (F:=fun j ↦ u i j • (Q i).atom j) (fun j _ ↦ contDiff_const.smul ((Q i).atom_reg j))]
    exact Finset.sum_congr rfl fun j _ ↦ kg_scale Ω _ _ ((Q i).atom_reg j)

end Test

end Packet

end RobustWave
