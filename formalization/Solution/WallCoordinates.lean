module

public import Solution.AlignedDirection
public import Solution.Normals
public import Solution.SpatialLap

/-! Reading the frozen weak wall inequality in one fixed chart, including at points away from its center. -/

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


def Boundary (B : Body d X) (p : X) (ρ : Vec d → ℝ) (x : Vec d) : Prop :=
  x ∈ (chartAt (Vec d) p).target ∧ Sm ρ ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
  ∀ᶠ y in 𝓝 x, (chartAt (Vec d) p).symm y ∈ B.D ↔ ρ y ≤ 0

theorem boundary_center (hρ : DefinesWall B p ρ) :
    Boundary B p ρ (chartAt (Vec d) p p) := ⟨mem_chart_target _ _,hρ⟩

theorem Boundary.near (h : Boundary B p ρ x) :
    ∀ᶠ y in 𝓝 x, ρ y = 0 → Boundary B p ρ y := by
  filter_upwards [(chartAt (Vec d) p).open_target.eventually_mem h.1,h.2.2.2.2.eventually_nhds,
    (h.2.1.continuous_fderiv (by simp)).continuousAt.eventually
      (isOpen_ne.mem_nhds h.2.2.2.1)] with y hy he hn
  exact fun hz ↦ ⟨hy,h.2.1,hz,hn,he⟩

theorem Boundary.wall (h : Boundary B p ρ x) : (chartAt (Vec d) p).symm x ∈ frontier B.D := by
  have he := h.2.2.2.2
  refine ⟨subset_closure (he.self_of_nhds.mpr h.2.2.1.le),fun hi ↦ ?_⟩
  obtain ⟨v,hv⟩ := positive_direction h.2.2.2.1
  have hm := ((chartAt (Vec d) p).symm.continuousAt h.1).eventually
    (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨s,hs,hh,ht⟩ := ((ray_increases (h.2.1.differentiable (by simp) x) hv).and
    ((ray_tendsto x v).eventually (he.and hm))).exists
  exact hs.not_ge ((hh.mp ht).trans_eq h.2.2.1.symm)

variable [IsManifold (Iₑ d) ∞ X]

theorem Boundary.transfer (h : Boundary B p ρ (chartAt (Vec d) p q))
    (hq : q ∈ (chartAt (Vec d) p).source) :
    ∃ σ, DefinesWall B q σ ∧
      σ =ᶠ[𝓝 (chartAt (Vec d) q q)] ρ ∘ changeChart (d:=d) q p := by
  let z := chartAt (Vec d) q q
  let T := changeChart (d:=d) q p
  have hz : z ∈ T.source := changeChart_source hq
  have ht := changeChart_smooth hz
  have hr := h.2.1
  have he : ∀ᶠ u in 𝓝 z, SmAt (ρ ∘ T) u :=
    (T.open_source.eventually_mem hz).mono fun u hu ↦ hr.contDiffAt.comp u (changeChart_smooth hu)
  obtain ⟨σ,hs,-,hg⟩ := smooth_extension (f:=ρ ∘ T) (isCompact_singleton (x:=z)) (by
    rintro _ (rfl : _ = z)
    exact he)
  have hh := hg _ (mem_singleton _)
  refine ⟨σ,⟨hs,?_,?_,?_⟩,hh⟩
  · rw [hh.eq_of_nhds,Function.comp_apply,show T z = _ from changeChart_center q p]
    exact h.2.2.1
  · rw [hh.fderiv_eq,fderiv_comp z (hr.differentiable (by simp) _) (ht.differentiableAt (by simp)),
      show T z = _ from changeChart_center q p]
    intro hd
    apply h.2.2.2.1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨u,rfl⟩ := (changeChart_bijective hz).2 v
    exact DFunLike.congr_fun hd u
  · have hm := ht.continuousAt.tendsto
    rw [show T z = _ from changeChart_center q p] at hm
    filter_upwards [hm.eventually h.2.2.2.2,hh,changeChart_inv hz] with u hu hu' hu''
    rw [hu'',hu']
    exact hu

end Rays

end RobustWave
