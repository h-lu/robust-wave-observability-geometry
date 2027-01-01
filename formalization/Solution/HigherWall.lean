module

public import Solution.PassPatch

/-! Add a constant to the wall multiplier to preserve all nonpositive sublevel bounds. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}


structure Higher (B : Body d X) (m : X → ℝ)  : Prop extends Raises B m where
  nonneg : ∀ x ∈ B.D, 0 ≤ m x

theorem Higher.bound (hm : Higher B m) (he : 0 ≤ e) (hi : positions i ∈ B.D ×ˢ B.D)
    (hh : pairCost L₀ τ m e i ≤ 0) : L₀ (positions i) + τ (times i) ≤ 0 :=
  (le_add_of_nonneg_right (mul_nonneg he (add_nonneg (hm.nonneg _ hi.1) (hm.nonneg _ hi.2)))).trans hh

variable [T2Space X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X]

theorem higher_exists (hB : Admissible B) : ∃ m, Higher B m := by
  obtain ⟨m,hm⟩ := raises_exists hB
  obtain ⟨c,hc⟩ := hB.2.1.bddBelow_image hm.regular.continuous.continuousOn
  refine ⟨fun x ↦ m x - c,⟨hm.regular.sub contMDiff_const,?_⟩,fun x hx ↦
    sub_nonneg.mpr (hc (mem_image_of_mem _ hx))⟩
  intro x hx
  have hd := (field_reg_at (mem_chart_source (Vec d) x) (hm.regular x)).differentiableAt
    (by simp)
  change 0 < fderiv ℝ (fun y ↦ (m ∘ (chartAt (Vec d) x).symm) y - c)
    (chartAt (Vec d) x x) _
  rw [(hd.hasFDerivAt.sub_const c).fderiv]
  exact hm.positive _ hx

end Rays

end RobustWave
