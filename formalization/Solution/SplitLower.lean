module

public import Solution.PositiveForm

/-! The two coordinate tests and their combined bound including the Christoffel corrections. -/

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


def srcH (G : TwoForm (Joint d)) : TwoForm (Site d) :=
  G.bilinearComp (ContinuousLinearMap.inl ℝ _ _) (ContinuousLinearMap.inl ℝ _ _)
def dstH (G : TwoForm (Joint d)) : TwoForm (Site d) :=
  G.bilinearComp (ContinuousLinearMap.inr ℝ _ _) (ContinuousLinearMap.inr ℝ _ _)

theorem split_lower (hj : j ∈ U ×ˢ V) (hh : Sums.Lower (U ×ˢ V) j q G) :
    Sums.Lower U j.1 (srcCov q) (srcH G) ∧ Sums.Lower V j.2 (dstCov q) (dstH G) := by
  constructor
  · have ht : Tendsto (fun y ↦ (y,j.2)) (𝓝[U] j.1) (𝓝[U ×ˢ V] j) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds,(show ∀ᶠ u in 𝓝[U] j.1, u ∈ U from self_mem_nhdsWithin).mono fun _ h ↦ ⟨h,hj.2⟩⟩
    filter_upwards [ht.eventually hh] with y hy
    rw [show (y,j.2)-j = (y-j.1,0) by ext <;> simp] at hy
    exact hy
  · have ht : Tendsto (fun y ↦ (j.1,y)) (𝓝[V] j.2) (𝓝[U ×ˢ V] j) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds),(show ∀ᶠ u in 𝓝[V] j.2, u ∈ V from self_mem_nhdsWithin).mono fun _ h ↦ ⟨hj.1,h⟩⟩
    filter_upwards [ht.eventually hh] with y hy
    rw [show (j.1,y)-j = (0,y-j.2) by ext <;> simp] at hy
    exact hy

def TestValue (B : Body d X) (p : X) (x : Vec d) (l : Cov d) (H : TwoForm (Site d))
    (v : Vec d) := H (nullV v) (nullV v) - l (kick B p x v)

theorem split_value (B : Body d X) (p : X) (j : Joint d) (q : Jet d) (he : Sums.Separate G)
    (r : ℝ) (v w : Vec d) :
    PairValue B p j q G r v w =
      r^2 * TestValue B p j.1.2 (srcCov q) (srcH G) v +
        TestValue B p j.2.2 (dstCov q) (dstH G) w := by
  have h₁ : (r • nullV v,(0:Site d)) = r • (nullV v,(0:Site d)) := by simp
  have h₂ : cor B p j r v w =
      r^2 • (kick B p j.1.2 v,(0:Site d)) + ((0:Site d),kick B p j.2.2 w) := by
    simp [cor]
  rw [PairValue,joined,he,h₁,map_smul G,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    h₂,map_add,map_smul,smul_eq_mul]
  change _ = r^2 * (G (nullV v,0) (nullV v,0) - q (kick B p j.1.2 v,0)) +
    (G (0,nullV w) (0,nullV w) - q (0,kick B p j.2.2 w))
  ring

end Rays

end RobustWave
