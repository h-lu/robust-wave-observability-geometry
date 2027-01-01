module

public import Solution.OpticalPatch

/-! Composition in the local derivative estimates, across charts and dimensions. -/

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


def entry (j : Slot n) : Site n →L[ℝ] ℝ :=
  match j with
  | none => ContinuousLinearMap.fst ℝ ℝ (Vec n)
  | some i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Vec n))

theorem components (x : Site n) : (∑ j, entry j x • basisST j) = x := by
  rw [Fintype.sum_option]
  change x.1 • ((1,0):Site n) + ∑ i, x.2 i • ((0,axis i):Site n) = x
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,sum_axis]

def ChartMap (d n : ℕ) {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [TopologicalSpace Y] [ChartedSpace (Vec n) Y] (φ : ℝ × X → ℝ × Y) (z : ℝ × X) :=
  ∀ᶠ x in 𝓝 z, ContMDiffAt (Iₛ d) (Iₛ n) ∞ φ x

theorem ChartMap.comp (h : ChartMap d n φ z) (hf : Local (d:=n) f (φ z)) :
    Local (d:=d) (f ∘ φ) z := by
  filter_upwards [h,h.self_of_nhds.continuousAt.eventually hf] with x hx hg
  exact hg.comp x hx

def readMap (q : Y) (φ : ℝ × X → ℝ × Y) (j : Slot n) := entry j ∘ coord q ∘ φ

variable [IsManifold (Iₑ d) ∞ X] [IsManifold (Iₑ n) ∞ Y]

omit [IsManifold (Iₑ d) ∞ X] in
theorem ChartMap.read (h : ChartMap d n φ z)
    (hq : (φ z).2 ∈ (chartAt (Vec n) q).source) (j : Slot n) :
    Local (d:=d) (readMap q φ j) z := by
  exact h.comp (Waves.source_pull hq (entry j).contDiff)

def express (d n : ℕ) {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [TopologicalSpace Y] [ChartedSpace (Vec n) Y] (p : X) (q : Y) (φ : ℝ × X → ℝ × Y) :=
  coord (d:=n) q ∘ φ ∘ decode (d:=d) p

theorem ChartMap.reg (h : ChartMap d n φ z) (hp : z.2 ∈ (chartAt (Vec d) p).source)
    (hq : (φ z).2 ∈ (chartAt (Vec n) q).source) :
    SmAt (express d n p q φ) (coord p z) := by
  have hh := h.self_of_nhds
  have hd := decode_regular (z:=coord p z) ((chartAt (Vec d) p).map_source hp)
  have hc := (coord_regular hq).comp z hh
  rw [←decode_coord hp] at hc
  have ht := hc.comp (coord p z) hd
  simpa +instances only [←modelWithCornersSelf_prod,chartedSpaceSelf_prod,
    contMDiffAt_iff_contDiffAt,express,Function.comp_assoc] using ht

end Lorentz.Repair

end RobustWave
