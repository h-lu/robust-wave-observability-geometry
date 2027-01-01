module

public import Solution.ArcMove

/-! Exact change of a quadratic test under the chart step when its linear term vanishes. -/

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


variable {z' : Site d}

theorem test_shift (z : Site d) (l : Cov d) (H : TwoForm (Site d)) (z' a : Site d) :
    test z l H (z'+a) =
      test z l H z' + fderiv ℝ (test z l H) z' a + H a a / 2 := by
  rw [test_df,test,test,add_sub_right_comm]
  simp only [map_add,add_apply]
  ring

def arcError (B : Body d X) (p : X) (z : Site d) (l : Cov d) (H : TwoForm (Site d))
    (v : Vec d) (t : ℝ) := H (chordV B p z.2 v t) (chordV B p z.2 v t) - l (kick B p z.2 v)

theorem arcError_zero (B : Body d X) (p : X) (z : Site d) (l : Cov d) (H : TwoForm (Site d))
    (v : Vec d) : arcError B p z l H v 0 = TestValue B p z.2 l H v := by
  simp [arcError,TestValue]

theorem arc_change (hv : Light B p z'.2 (fderiv ℝ (test z l H) z') v) (t : ℝ) :
    test z l H (arc B p z' v t) = test z l H z' + t^2 / 2 *
      arcError B p z' (fderiv ℝ (test z l H) z') H v t := by
  have he := hv.2
  rw [arc,test_shift,map_smul,map_smul H,smul_apply,map_smul,arcError]
  have hv' : fderiv ℝ (test z l H) z' (chordV B p z'.2 v t) =
      -(t/2) * fderiv ℝ (test z l H) z' (kick B p z'.2 v) := by
    rw [chordV,map_sub,map_smul,smul_eq_mul,nullV,he,zero_sub,neg_mul]
  rw [hv']
  simp only [smul_eq_mul]
  ring

variable (hB : Admissible B)
include hB

theorem follow (hx : z.2 ∈ (chartAt (Vec d) p).target)
    (hv : Flex B p z.2 l v) (H : TwoForm (Site d)) :
    ∃ f : Site d → Vec d, f z = v ∧ ContinuousAt f z ∧
      ∀ᶠ a in 𝓝 z, Light B p a.2 (fderiv ℝ (test z l H) a) (f a) := by
  let k := fun a : Site d ↦ (a.2,fderiv ℝ (test z l H) a)
  have hk : Tendsto k (𝓝 z) (𝓝 (z.2,l)) := by
    have he : k z = (z.2,l) := by simp [k,test_first]
    rw [←he]
    exact continuousAt_snd.prodMk_nhds
      ((test_reg z l H).fderiv_right (m:=∞) (by simp)).continuous.continuousAt
  obtain ⟨f,hf,hh⟩ := hv.field hB hx
  refine ⟨f ∘ k,by simp [k,test_first,hf],?_,hk.eventually (hh.mono (fun _ h ↦ h.2))⟩
  rw [continuousAt_def,Function.comp_apply,show k z = (z.2,l) by simp [k,test_first]]
  exact hh.self_of_nhds.1.continuousAt.tendsto.comp hk

end Rays

end RobustWave
