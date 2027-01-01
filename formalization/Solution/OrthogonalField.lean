module

public import Solution.BeamReach
public import Solution.TangentControl

/-! A local smooth orthogonal completion step in the physical metric. -/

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

namespace Ortho
variable {n : ℕ} {ρ : Vec d → ℝ} {G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
  {U : Fin n → Vec d} {V : Fin n → Vec d → Vec d}


def Unit (G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ) (U : Fin n → Vec d) :=
  ∀ i j, G (U i) (U j) = if i = j then 1 else 0

theorem perp (hn : n < d) (G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ) (U : Fin n → Vec d) :
    ∃ u : Vec d, u ≠ 0 ∧ ∀ i, G (U i) u = 0 := by
  let A : Vec d →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i ↦ (G (U i)).toLinearMap
  have hh : ¬Function.Injective A := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    simp [Vec] at hd
    exact hn.not_ge hd
  rw [Function.Injective] at hh
  push Not at hh
  obtain ⟨u,v,h,h'⟩ := hh
  refine ⟨u-v,sub_ne_zero.mpr h',fun i ↦ ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congr_fun h i)

def remove (G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ) (U : Fin n → Vec d) (w : Vec d) :=
  w - ∑ i, G (U i) w • U i

theorem perpendicular (h : Unit G U) (w : Vec d) (j : Fin n) :
    G (U j) (remove G U w) = 0 := by
  simp [remove,map_sum,h _ _]

def eval (V : Fin n → Vec d → Vec d) (y : Vec d) := fun i ↦ V i y

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem extend (hn : n < d) (hx : x ∈ (chartAt (Vec d) p).target)
    (hr : ∀ i, Sm (V i)) (hv : ∀ᶠ y in 𝓝 x, Unit (gForm B p y) (eval V y)) :
    ∃ F : Vec d → Vec d, Sm F ∧ ∀ᶠ y in 𝓝 x,
      gForm B p y (F y) (F y) = 1 ∧ ∀ i, gForm B p y (V i y) (F y) = 0 := by
  obtain ⟨a,ha,h⟩ := perp hn (gForm B p x) (eval V x)
  let R := fun y ↦ remove (gForm B p y) (eval V y) a
  have hx' : R x = a := by simp [R,remove,h]
  have hh : ∀ᶠ y in 𝓝 x, SmAt R y ∧ y ∈ (chartAt (Vec d) p).target := by
    filter_upwards [(chartAt _ _).open_target.eventually_mem hx] with y hy
    refine ⟨contDiffAt_const.sub (ContDiffAt.sum fun i _ ↦ ?_),hy⟩
    exact (((hB.form_smooth hy).clm_apply (hr i).contDiffAt).clm_apply
      contDiffAt_const).smul (hr i).contDiffAt
  have hu := hh.and (hh.self_of_nhds.1.continuousAt.eventually_ne (hx'.trans_ne ha))
  have hs : ∀ᶠ y in 𝓝 x, SmAt (fun z ↦ toUnit B p z (R z)) y := by
    filter_upwards [hu] with y hy
    have hp := gForm_pos B hy.1.2 hy.2
    have hc := ((hB.form_smooth hy.1.2).clm_apply hy.1.1).clm_apply hy.1.1
    exact ((hc.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul hy.1.1
  obtain ⟨F,hF,he⟩ := Waves.extend_germ hs
  refine ⟨F,hF,?_⟩
  filter_upwards [he,hv,hu] with y hy hg ht
  rw [hy]
  refine ⟨toUnit_unit B ht.1.2 ht.2,fun i ↦ ?_⟩
  rw [toUnit,map_smul,show gForm B p y (V i y) (R y) = 0 from perpendicular hg a i,smul_zero]

end Ortho

end Rays

end RobustWave
