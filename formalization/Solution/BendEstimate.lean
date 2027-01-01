module

public import Solution.WallLevelJet

/-! At low velocity the possible negative part of the geodesic second derivative is small relative to the wall height and first derivative. -/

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
variable {ρ σ : Vec d → ℝ} {q : X}


theorem bend_scale (B : Body d X) (p : X) (ρ : Vec d → ℝ) (x v : Vec d) (s : ℝ) :
    bend B p ρ (x,s • v) = s^2 * bend B p ρ (x,v) := by
  simp only [bend,spaceHess,gamma_scale,map_smul,smul_apply,smul_eq_mul]
  ring

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB
theorem Boundary.bend_flat (h : Boundary B p ρ x) :
    fderiv ℝ (bend B p ρ) (x,0) = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  have hd := along (h.bend_reg hB 0) (u,v)
  have he := along (h.bend_reg hB v) (u,0)
  have hf := ((hasDerivAt_id' (0:ℝ)).pow 2).fun_mul he
  have hh : (fun s : ℝ ↦ bend B p ρ ((x,0)+s • (u,v))) =
      fun s : ℝ ↦ s^2 * bend B p ρ ((x,v)+s • (u,0)) := by
    ext s
    simp only [Prod.smul_mk,Prod.mk_add_mk,zero_add,smul_zero,add_zero,bend_scale]
  rw [hh] at hd
  simpa using hd.unique hf

theorem Boundary.estimate (hw : WeakWall B) (h : Boundary B p ρ x) :
    ∀ᶠ a in 𝓝 (x,(0:Vec d)), 0 < ρ a.1 → |fderiv ℝ ρ a.1 a.2| ≤ 2 * ρ a.1 →
      -ρ a.1 < bend B p ρ a := by
  obtain ⟨L,hL⟩ := h.jet_sub
  have hh : ∀ᶠ a in 𝓝 (x,(0:Vec d)), jetPair ρ a = 0 → 0 ≤ bend B p ρ a := by
    filter_upwards [continuousAt_fst.eventually h.near] with a ha he
    exact (ha (congr_arg Prod.fst he)).curved hB hw (congr_arg Prod.snd he)
  have he := submersion_error (f:=jetPair ρ) (a:=(x,0))
    (Eventually.of_forall fun _ ↦ (jet_reg h.2.1).contDiffAt)
    (by simp [jetPair,h.2.2.1]) hL (h.bend_reg hB 0) (h.bend_flat hB) hh
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [he] with a ha hz hd
  have hg : ‖jetPair ρ a‖ ≤ 2 * ρ a.1 := by
    rw [jetPair,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hz]
    exact max_le (by linarith) hd
  linarith

end Rays

end RobustWave
