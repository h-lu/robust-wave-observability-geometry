module

public import Solution.CentralRates

/-! Complete normalized field, comparison weight and residual estimates, before making the simultaneous coefficient choice. -/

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

open Batch

omit h in
theorem shell_jet (T : Track d (Vec d) W) (P : Region d) : Jets T 0 false (fun _ ↦ shell P) :=
  Jets.fixed T (Kernel.local_flat (shell_reg P) _)

variable (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include hw

theorem inner : Jets T 1 false (fun i ↦ (Q i).inner) := by
  rcases h.thin.split (fun i ↦ P.coreSet (T.atPt i)) with hc|hc
  · exact (shell_jet T P).mul (h.setup.core_bounds (h.env_grade hw hc))
  · exact (Jets.zero T _ _).congr (hc.mono fun i hi ↦ ((Q i).inner_out hi).symm)

theorem base : Jets T 1 false (fun i ↦ (Q i).base) := by
  rcases h.thin.split (fun i ↦ P.coreSet (T.atPt i)) with hc|hc
  · exact (shell_jet T P).mul (h.setup.weights (h.env_grade hw hc))
  · exact (Jets.zero T _ _).congr (hc.mono fun i hi ↦ ((Q i).base_out hi).symm)

theorem weight : Jets T 1 false (fun i ↦ (Q i).H) :=
  (h.base hw).add (h.pool (h.side_grade hw))

theorem inner_error {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω) :
    Jets T 1 true (fun i ↦ kg Ω (Q i).N (Q i).inner) := by
  rcases h.thin.split (fun i ↦ P.coreSet (T.atPt i)) with hc|hc
  · rcases h.thin.split (fun i ↦ ‖(T.atPt i).2-P.p‖ < P.r/2) with he|he
    · have hd : 1 ≤ d := by have := P.dim; omega
      apply (h.setup.error_bounds hd Ω (h.env_grade hw hc) (h.kernel_decay hc)).congr
      exact he.mono fun i hi ↦ (kg_congr Ω _ ((Q i).inner_in hi)).symm
    · exact kg_jets hΩ h.mass ((shell_jet T P).mul (h.setup.core_bounds
        (h.env_small hw hc (he.mono fun _ hi ↦ le_of_not_gt hi))))
  · apply kg_jets hΩ h.mass
    exact (Jets.zero T _ _).congr (hc.mono fun i hi ↦ ((Q i).inner_out hi).symm)

variable {u : ι → Coeff P} (hu : ∀ᶠ i in R.l, u i ∈ cube (Index P))
include hu


theorem trial : Jets T 1 false (fun i ↦ (Q i).trial (u i)) :=
  (h.inner hw).add (h.waves hu (h.side_grade hw))

theorem trial_error {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω) :
    Jets T 1 true (fun i ↦ kg Ω (Q i).N ((Q i).trial (u i))) := by
  apply ((h.inner_error hw hΩ).add (h.waves_error hu (h.side_grade hw) hΩ)).congr
  filter_upwards [h.active] with i hi
  have he := (Q i).wave_expansion (u i) hi.2
  have hh := smooth_sum (A:=(Q i).keys (T.atPt i)) (f:=fun j ↦ u i j • (Q i).atom j)
    (fun j _ ↦ contDiff_const.smul ((Q i).atom_reg j))
  apply EventuallyEq.symm
  apply (kg_congr Ω _ ((Q i).trial_model (u i) hi.2)).trans
  rw [model,kg_add _ _ (Q i).inner_reg hh]
  exact (EventuallyEq.refl _ _).add (kg_congr Ω _ he.symm)

end Test

end Packet

end RobustWave
