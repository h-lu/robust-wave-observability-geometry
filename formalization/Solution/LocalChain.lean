module

public import Solution.LocalMaps

/-! The full directional chain rule in coordinates, with smooth coefficient functions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

open Rays
open Rays.Waves (Slot)
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [TopologicalSpace Y] [ChartedSpace (Vec n) Y]
    {p : X} {q : Y} {z : ℝ × X} {r : ℝ × Y} {f : ℝ × Y → ℝ} {g : ℝ × X → ℝ}
    {φ : ℝ × X → ℝ × Y}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W} {S : Track n Y W}
    {F : Family ι X} {G : Family ι Y} {m : ℕ} {e : ℤ} {c : Bool}
variable [IsManifold (Iₑ d) ∞ X] [IsManifold (Iₑ n) ∞ Y]


variable (hp : z.2 ∈ (chartAt (Vec d) p).source)
    (hq : (φ z).2 ∈ (chartAt (Vec n) q).source)
    (h : ChartMap d n φ z)
include hp hq h

omit [IsManifold (Iₑ n) ∞ Y] in
theorem ChartMap.expr (f : ℝ × Y → ℝ) :
    localField p (f ∘ φ) =ᶠ[𝓝 (coord (d:=d) p z)] localField q f ∘ express d n p q φ := by
  have hd := (decode_regular (z:=coord p z) ((chartAt _ _).map_source hp)).continuousAt.tendsto
  rw [decode_coord hp] at hd
  filter_upwards [hd.eventually (h.self_of_nhds.continuousAt.eventually (patch hq))] with x hx
  exact (congrArg f (decode_coord hx)).symm

theorem ChartMap.component (v : Site d) (j : Slot n) :
    dir p v (readMap q φ j) z =
      entry j (fderiv ℝ (express d n p q φ) (coord p z) v) := by
  have he := (entry j).hasFDerivAt.comp (coord p z)
    ((h.reg hp hq).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (entry j ∘ express d n p q φ) (coord p z) v = _
  rw [he.fderiv]
  rfl

theorem ChartMap.rule (hf : Local (d:=n) f (φ z)) (v : Site d) :
    dir p v (f ∘ φ) z = ∑ j : Slot n, dir p v (readMap q φ j) z * dir q (basisST j) f (φ z) := by
  have he : express d n p q φ (coord p z) = coord q (φ z) := by
    simp only [express,Function.comp_apply,decode_coord hp]
  have ha : DifferentiableAt ℝ (localField q f) (express d n p q φ (coord p z)) :=
    he.symm ▸ (hf.chart hq).differentiableAt (by simp)
  rw [dir,(h.expr hp hq f).fderiv_eq,
    fderiv_comp _ ha ((h.reg hp hq).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,he]
  conv_lhs => rhs; rw [← components (fderiv ℝ (express d n p q φ) (coord p z) v)]
  simp only [map_sum,map_smul,smul_eq_mul,h.component hp hq]
  rfl

end Lorentz.Repair

end RobustWave
