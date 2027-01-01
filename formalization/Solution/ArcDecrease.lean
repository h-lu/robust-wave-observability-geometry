module

public import Solution.ArcTest

/-! Uniform quadratic improvement for either time sign, including steps that require projection. -/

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


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem arc_decrease (hg : Agrees B g)
    (hz : z.2 ∈ (chartAt (Vec d) p).target) (hm : (decode p z).2 ∈ B.D)
    (ho : Outward B p z.2 l) (hv : Flex B p z.2 l v)
    (hn : TestValue B p z.2 l H v < 0) (hk : K ∈ 𝓝 (decode p z)) :
    ∃ c > (0:ℝ), ∃ f : Site d → Vec d, ∀ᶠ a in 𝓝 (z,(0:ℝ)),
      gForm B p a.1.2 (f a.1) (f a.1) = 1 ∧
      push B p g (arc B p a.1 (f a.1) a.2) ∈ K ∧
      test z l H (coord p (push B p g (arc B p a.1 (f a.1) a.2))) ≤
        test z l H a.1 - c * a.2^2 := by
  let τ := test z l H
  let a₀ := (z,(0:ℝ))
  obtain ⟨f,hf,hc,ht⟩ := follow hB hz hv H
  have hd : ContinuousAt (fderiv ℝ τ) z :=
    ((test_reg z l H).fderiv_right (m:=∞) (by simp)).continuous.continuousAt
  have hdf : fderiv ℝ τ z = l := test_first z l H
  have hh : ∀ᶠ y in 𝓝 z, τ (coord p (push B p g y)) ≤ τ y :=
    hg.order hB hz hm ((test_reg z l H).contDiffAt.of_le (by simp)) (by rw [hdf]; exact ho)
  have hp : Tendsto (push B p g) (𝓝 z) (𝓝 (decode p z)) := by
    have he := (push_reg hB hg hz hm).self_of_nhds.1.tendsto
    have he' : push B p g z = decode p z := by
      rw [push,project_mem g (show (chartAt (Vec d) p).symm z.2 ∈ B.D from hm)]
      rfl
    rwa [he'] at he
  have ha : Tendsto (fun a : Site d × ℝ ↦ arc B p a.1 (f a.1) a.2) (𝓝 a₀) (𝓝 z) := by
    have he := (arc_cont hB (u₀:=a₀) continuousAt_fst hz
      (hc.comp continuousAt_fst) continuousAt_snd).tendsto
    simpa only [a₀,Function.comp_apply,arc_zero] using he
  let D := fun a : Site d × ℝ ↦ arcError B p a.1 (fderiv ℝ τ a.1) H (f a.1) a.2
  have hD : ContinuousAt D a₀ := by
    have hv' := chordV_cont hB (u₀:=a₀) continuousAt_fst hz
      (hc.comp continuousAt_fst) continuousAt_snd
    exact ((H.continuous.continuousAt.comp hv').clm_apply hv').sub
      ((hd.comp continuousAt_fst).clm_apply (continuousAt_const.prodMk_nhds
        (hB.gamma_cont continuousAt_fst.snd hz (hc.comp continuousAt_fst) (hc.comp continuousAt_fst))))
  have hD' : D a₀ < 0 := by simpa only [D,a₀,arcError_zero,hdf,hf] using hn
  obtain ⟨e,he,he'⟩ := exists_between hD'
  refine ⟨-e/2,div_pos (neg_pos.mpr he') (by norm_num),f,?_⟩
  filter_upwards [continuousAt_fst.eventually ht,ha.eventually hh,(hp.comp ha).eventually hk,
    hD.eventually (gt_mem_nhds he)] with a hv' ha' hk' hD''
  refine ⟨hv'.1,hk',ha'.trans ?_⟩
  rw [show τ = test z l H from rfl,arc_change hv']
  have hi := mul_le_mul_of_nonneg_left (show D a ≤ e from le_of_lt hD'') (sq_nonneg a.2)
  change τ a.1 + a.2^2 / 2 * D a ≤ τ a.1 - -e/2 * a.2^2
  linarith

end Rays

end RobustWave
