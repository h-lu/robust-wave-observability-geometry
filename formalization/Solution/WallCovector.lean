module

public import Solution.WallProfile

/-! At the wall the differential of the chosen positive factor is the inward unit covector. -/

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
variable {a : X → ℝ} {ρ H : Vec d → ℝ} {z : Site d} {t₀ : ℝ}
open Divide Optics 


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (ha : Factor B a)
include hB ha

theorem ProfileAt.inward (h : ProfileAt a p x H) (hρ : Boundary B p ρ x) :
    chartGrad B p H x = -unitOut B p ρ x := by
  have hh : H x = 0 := h.eval.trans (ha.on _ hρ.wall)
  have hu : gForm B p x (chartGrad B p H x) (chartGrad B p H x) = 1 :=
    (sharp_apply B h.target _ _).trans (h.unit hB ha hh)
  have ht : gForm B p x (chartGrad B p H x) (unitOut B p ρ x) = -1 :=
    (sharp_apply B h.target _ _).trans (h.slope hB ha hρ)
  by_contra hn
  have hp := gForm_pos B h.target (sub_ne_zero.mpr hn)
  rw [sub_neg_eq_add,map_add (gForm B p x),add_apply,map_add,map_add,hu,ht,gForm_symm B p x (unitOut B p ρ x)
      (chartGrad B p H x),ht,normal_one B h.target hρ.2.2.2.1] at hp
  norm_num at hp

theorem ProfileAt.normal (h : ProfileAt a p x H) (hρ : Boundary B p ρ x) (v : Vec d) :
    fderiv ℝ H x v = -gForm B p x (unitOut B p ρ x) v := by
  rw [←sharp_apply B h.target]
  change gForm B p x (chartGrad B p H x) v = _
  rw [h.inward hB ha hρ,map_neg,neg_apply]

theorem ProfileAt.transverse (h : ProfileAt a p x H) (hρ : Boundary B p ρ x)
    (hv : fderiv ℝ ρ x v ≠ 0) : fderiv ℝ H x v ≠ 0 := by
  rw [h.normal hB ha hρ,normal_apply B h.target]
  exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (normalScale_pos B h.target hρ.2.2.2.1).ne') hv)

omit [IsManifold (Iₑ d) ∞ X] in
theorem ProfileAt.level (h : ProfileAt a p x H) (hρ : Boundary B p ρ x) :
    ∀ᶠ y in 𝓝 x, H y = 0 ↔ ρ y = 0 := by
  filter_upwards [h.near,hρ.near,hρ.near_wall hB] with y hy hw hb
  rw [hy.eval]
  exact ⟨fun he ↦ (hb (ha.zero he)).2.2.1,fun he ↦ ha.on _ (hw he).wall⟩

end Rays

end RobustWave
