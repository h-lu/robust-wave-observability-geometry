module

public import Solution.QuotientBounds

/-! Spatial representative of the physical wall factor and its normalization in an arbitrary coordinate patch. -/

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


structure ProfileAt (a : X → ℝ) (p : X) (x : Vec d) (H : Vec d → ℝ) : Prop where
  target : x ∈ (chartAt (Vec d) p).target
  reg : Sm H
  eq : H =ᶠ[𝓝 x] a ∘ (chartAt (Vec d) p).symm

omit [MeasurableSpace X] in
theorem ProfileAt.near (h : ProfileAt a p x H) : ∀ᶠ y in 𝓝 x, ProfileAt a p y H := by
  filter_upwards [(chartAt _ _).open_target.eventually_mem h.target,h.eq.eventuallyEq_nhds]
    with y ht he
  exact ⟨ht,h.reg,he⟩

omit [MeasurableSpace X] in
theorem ProfileAt.eval (h : ProfileAt a p x H) : H x = a ((chartAt (Vec d) p).symm x) :=
  h.eq.eq_of_nhds

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (ha : Factor B a)
include ha

theorem Factor.profile (hx : x ∈ (chartAt (Vec d) p).target) :
    ∃ H, ProfileAt a p x H := by
  have hr : ∀ᶠ y in 𝓝 x, SmAt (a ∘ (chartAt (Vec d) p).symm) y := by
    filter_upwards [(chartAt _ _).open_target.eventually_mem hx] with y hy
    have hh := field_reg_at ((chartAt _ _).map_target hy) (ha.reg _)
    rwa [(chartAt _ _).right_inv hy] at hh
  obtain ⟨H,hs,he⟩ := Waves.extend_germ hr
  exact ⟨H,hx,hs,he⟩

include hB

theorem ProfileAt.unit (h : ProfileAt a p x H) (hx : H x = 0) :
    fderiv ℝ H x (chartGrad B p H x) = 1 := by
  rw [h.eval] at hx
  have hw := ha.zero hx
  have he := wall_gradient hB ha.reg ha.on hw a
  rw [ha.slope _ hw,gradDot_chart B ((chartAt _ _).map_target h.target) (ha.reg _) (ha.reg _),
    (chartAt _ _).right_inv h.target] at he
  rw [chartGrad,h.eq.fderiv_eq]
  exact he.trans (by norm_num)

theorem ProfileAt.slope (h : ProfileAt a p x H) (hρ : Boundary B p ρ x) :
    fderiv ℝ H x (unitOut B p ρ x) = -1 := by
  have hs := (chartAt _ _).map_target h.target
  have he := (chartAt _ _).right_inv h.target
  have hh := hB.normalD_chart (ρ:=ρ) hρ.wall hs (hρ.2.1.differentiable (by simp) _)
    (by rw [he]; exact hρ.2.2.2.1) (by rw [he]; exact hρ.2.2.1)
    (by rw [he]; exact hρ.2.2.2.2) (ha.reg _)
  rw [he] at hh
  rw [h.eq.fderiv_eq,←hh,ha.slope _ hρ.wall]

theorem ProfileAt.regular (h : ProfileAt a p x H) (t : ℝ) :
    Divide.Regular (fixed H) (t,x) := by
  intro hx
  refine ⟨(0,chartGrad B p H x),?_⟩
  have hh := (h.reg.differentiable (by simp) x).hasFDerivAt.comp (t,x)
    (hasFDerivAt_id (𝕜:=ℝ) (t,x)).snd
  rw [show fderiv ℝ (fixed H) (t,x) = _ from hh.fderiv]
  exact (h.unit hB ha hx).trans_ne one_ne_zero

end Rays

end RobustWave
