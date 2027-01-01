module

public import Solution.WallGeodesic

/-! Half squared length has a nonnegative outward derivative at either wall endpoint. -/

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


theorem start_inward {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Icc (0:ℝ) 1 → f t ≤ f 0) : v ≤ 0 := by
  by_contra! h
  obtain ⟨s,hs,hg,hl,hr⟩ := ((increases_right hf h).and
    ((hm.filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
        ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : ∀ᶠ s in 𝓝 (0:ℝ), s < 1).filter_mono
          nhdsWithin_le_nhds)))).exists
  exact hs.not_ge (hg ⟨hl.le,hr.le⟩)

theorem end_outward {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 1)
    (hm : ∀ᶠ t in 𝓝 (1:ℝ), t ∈ Icc (0:ℝ) 1 → f t ≤ f 1) : 0 ≤ v := by
  have hr : HasDerivAt (fun t : ℝ ↦ 1-t) (-1) 0 := (hasDerivAt_id' _).const_sub _
  have hd : HasDerivAt (fun t ↦ f (1-t)) (-v) 0 := by
    have he : HasDerivAt f v (1-0) := by simpa
    simpa [Function.comp_def] using he.comp 0 hr
  have ht := hr.continuousAt.tendsto
  rw [sub_zero] at ht
  refine neg_nonpos.mp (start_inward hd ?_)
  filter_upwards [ht.eventually hm] with t hh hl
  rw [sub_zero]
  exact hh ⟨sub_nonneg.mpr hl.2,sub_le_self _ hl.1⟩

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable {ρ : Vec d → ℝ}
theorem Stays.first (hs : A.Stays a) (hc : A.Close a) (h : Boundary B p ρ a.1) :
    fderiv ℝ ρ a.1 (A.startV a) ≤ 0 := by
  have ht := (hc.1 0 (left_mem_Icc.mpr zero_le_one)).point.continuousAt.tendsto
  rw [pos_zero,hc.fst] at ht
  have h₁ := (hc.1 0 (left_mem_Icc.mpr zero_le_one)).height h.2.1
  rw [pos_zero,vel_zero,hc.fst] at h₁
  apply start_inward h₁
  filter_upwards [ht.eventually h.2.2.2.2] with t hm ht'
  rw [pos_zero,hc.fst,h.2.2.1]
  exact hm.mp (hs _ ht')

theorem Stays.last (hs : A.Stays a) (hc : A.Close a) (h : Boundary B p ρ a.2) :
    0 ≤ fderiv ℝ ρ a.2 (A.endV a) := by
  have ht := (hc.1 1 (right_mem_Icc.mpr zero_le_one)).point.continuousAt.tendsto
  rw [hc.last] at ht
  have h₁ := (hc.1 1 (right_mem_Icc.mpr zero_le_one)).height h.2.1
  rw [hc.last] at h₁
  apply end_outward h₁
  filter_upwards [ht.eventually h.2.2.2.2] with t hm ht'
  rw [hc.last,h.2.2.1]
  exact hm.mp (hs _ ht')

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Stays.action_left (hs : A.Stays a) (hc : A.Close a) (h : Boundary B p ρ a.1) :
    0 ≤ fderiv ℝ A.action a (sharp B p a.1 (fderiv ℝ ρ a.1),0) := by
  rw [hc.df hB,map_zero,zero_sub,gForm_symm,sharp_apply B h.1]
  exact neg_nonneg.mpr (hs.first hc h)

theorem Stays.action_right (hs : A.Stays a) (hc : A.Close a) (h : Boundary B p ρ a.2) :
    0 ≤ fderiv ℝ A.action a (0,sharp B p a.2 (fderiv ℝ ρ a.2)) := by
  rw [hc.df hB,map_zero,sub_zero,gForm_symm,sharp_apply B h.1]
  exact hs.last hc h

end Flight

end Rays

end RobustWave
