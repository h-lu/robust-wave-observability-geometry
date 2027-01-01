module

public import Solution.ColumnInclusion

/-! Transporting a finite family onto a common countable coefficient space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}


structure Complete {ι : Type*} [Fintype ι] (Z : ι → P₀.Note p₀) : Prop where
  count : (Fintype.card ι : ℝ) ≤ p₀.μ
  face : ∀ L ∈ P₀.grid.blocks, ∀ z, P₀.Includes L z → r z.2 = 0 →
    Screen.Matches (n:=d) L.guide.U.axis.axes P₀.C
      (synth fun i ↦ (Z i).face L z) (p₀.μ^5 * p₀.μ^2) P₀.s
  full : ∀ L ∈ P₀.grid.blocks, ∀ z, P₀.Includes L z → sufficient p₀ (r z.2) →
    Screen.Matches (idSpace (d+1)) P₀.C
      (synth fun i ↦ (Z i).all L z) (p₀.μ^5 * loss p₀ (r z.2)) P₀.s

theorem Complete.realize [T2Space X] {ι : Type*} [Fintype ι] {Z : ι → P₀.Note p₀}
    (h : Complete Z) : Nonempty (P₀.Collection p₀) := by
  let s := Finset.range (Fintype.card ι)
  let f := fun i : ι ↦ (Fintype.equivFin ι i).val
  have hf : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin ι).injective
  let e : ι → s := fun i ↦ ⟨f i,Finset.mem_range.mpr (Fintype.equivFin ι i).isLt⟩
  have he : Function.Injective e := fun _ _ eq ↦ hf (congrArg Subtype.val eq)
  let Y := Function.extend f Z (fun _ ↦ silent P₀ p₀)
  have hy (i) : Y (e i) = Z i := hf.extend_apply ..
  refine ⟨s,Y,by simpa only [s,Finset.card_range] using h.count,?_,?_⟩
  · intro L hL z hz hr
    rw [←one_mul (p₀.μ^5 * _)]
    apply include_matches (h.face L hL z hz hr) he zero_le_one
    exact fun i ↦ ⟨1,by simp,by rw [hy,one_smul]⟩
  intro L hL z hz hr
  rw [←one_mul (p₀.μ^5 * _)]
  apply include_matches (h.full L hL z hz hr) he zero_le_one
  exact fun i ↦ ⟨1,by simp,by rw [hy,one_smul]⟩

end Recovery.Compass.Plan

end RobustWave
