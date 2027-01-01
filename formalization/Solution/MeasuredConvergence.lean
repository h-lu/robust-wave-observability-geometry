module

public import Solution.BeamSymbolLimit

/-! Convergence of all entries suffices for convergence of a measured jet in operator norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Measurement

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer Select Lorentz.Repair
open Waves (Slot)
variable {n d : ℕ} {u v w : Site d → Site d} {f g a b : Site d → ℝ} {x y z : Site d}
  {l h r s : ℝ} {i j : Slot n}
local notation "slot" => Lorentz.Repair.entry
open Packet (word word_cons word_nil)
variable {m : ℕ} {w₀ : List (Site d)} {w₁ : List (Field d)}
open Waves Real
variable {ι : Type*} {μ : Filter ι} {D : ι → Beam d} {Z : ι → Site d}
    {T : Tube d} {F : Op d} {P : Mark d}


theorem pack_limit {p : ι → Site n}
    (h₀ : ∀ j, Tendsto (fun i ↦ slot j (p i)) μ (𝓝 0)) : Tendsto p μ (𝓝 0) := by
  have hh (j : Slot n) (_ : j ∈ Finset.univ) :
      Tendsto (fun i ↦ slot j (p i) • basisST j) μ (𝓝 (0 : Site n)) := by
    simpa only [zero_smul] using (h₀ j).smul (tendsto_const_nhds (x:=basisST j))
  simpa only [components,Finset.sum_const_zero] using! tendsto_finsetSum _ hh

theorem bend_limit {B : ι → Bend n}
    (h₀ : ∀ j k, Tendsto (fun i ↦ slot k (B i (basisST j))) μ (𝓝 0)) :
    Tendsto B μ (𝓝 0) := by
  have hh (j : Slot n) (_ : j ∈ Finset.univ) :
      Tendsto (fun i ↦ (slot j).smulRight (B i (basisST j))) μ (𝓝 (0 : Bend n)) := by
    let L := ContinuousLinearMap.smulRightL ℝ (Site n) (Site n) (slot j)
    have he := (L.continuous.tendsto _).comp (pack_limit (p:=fun i ↦ B i (basisST j)) (h₀ j))
    rw [map_zero] at he
    exact he
  have ht := tendsto_finsetSum _ hh
  simp only [Finset.sum_const_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  apply ContinuousLinearMap.ext
  intro x
  simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
  conv_rhs => rw [←components x,map_sum]
  simp only [map_smul]

theorem jet_limit {J : ι → Select.Jet n}
    (h₀ : Tendsto (fun i ↦ (J i).1.1) μ (𝓝 0))
    (h₁ : ∀ j, Tendsto (fun i ↦ slot j (J i).1.2) μ (𝓝 0))
    (h₂ : ∀ j k, Tendsto (fun i ↦ slot k ((J i).2 (basisST j))) μ (𝓝 0)) :
    Tendsto J μ (𝓝 0) :=
  (h₀.prodMk_nhds (pack_limit h₁)).prodMk_nhds (bend_limit h₂)

end Rays.Measurement

end RobustWave
