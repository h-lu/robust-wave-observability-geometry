module

public import Solution.PhysicalGain

/-! The closed limiting set satisfies the all-directions test throughout the active neighborhood. -/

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


theorem strict_matrix (hn : TestValue B p z.2 l H v < 0) :
    ∃ ε > (0:ℝ), TestValue B p z.2 l (H + ε • euclid d) v < 0 := by
  have hp := euclid_pos (v:=nullV v) (by intro h; simpa [nullV] using congrArg Prod.fst h)
  refine ⟨(-TestValue B p z.2 l H v/2) / euclid d (nullV v) (nullV v),
    div_pos (div_pos (neg_pos.mpr hn) (by norm_num)) hp,?_⟩
  simp only [TestValue,add_apply,smul_apply,smul_eq_mul,div_mul_cancel₀ _ hp.ne'] at *
  linarith

variable [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] in
theorem strict_chart (hz : z.2 ∈ (chartAt (Vec d) p).target)
    (hh : Sums.Lower (chartSet p L) z l H) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 (decode p z), y ∈ L → y ≠ decode p z →
      (test z l (H + ε • euclid d) ∘ coord p) (decode p z) <
        (test z l (H + ε • euclid d) ∘ coord p) y := by
  have hs : (decode p z).2 ∈ (chartAt (Vec d) p).source := (chartAt (Vec d) p).map_target hz
  have ht := coord_within hs L
  rw [coord_decode hz] at ht
  filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually hh),continuousAt_snd.eventually
    ((chartAt (Vec d) p).open_source.eventually_mem hs)] with y hy hy'
  intro hm hn
  have hne : coord p y - z ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hn ((decode_coord hy').symm.trans (congrArg (decode p) h)))
  have hpos := mul_pos he (euclid_pos hne)
  have hle : 0 ≤ l (coord p y-z) + H (coord p y-z) (coord p y-z)/2 := hy hm
  simp only [Function.comp_apply,coord_decode hz,test,sub_self,map_zero,
    add_apply,smul_apply,smul_eq_mul]
  linarith

theorem counter_all (hB : Admissible B) (hg : Agrees B g)
    (hw : Walks B p g S M (decode p z)) (hc : Game.Counter S R M L)
    (hz : z.2 ∈ (chartAt (Vec d) p).target) (hm : (decode p z).2 ∈ B.D)
    (hy : decode p z ∈ L) (hr : R ∈ 𝓝 (decode p z)) :
    All B p (chartSet p L) z := by
  intro l H hh ho v hv
  by_contra! hn
  obtain ⟨ε,he,hh'⟩ := strict_matrix hn
  refine hc _ hy hr _ ?_ (strict_chart hz hh he) (walk_gain hB hg hw hz hm ho hv hh')
  have hs : (decode p z).2 ∈ (chartAt (Vec d) p).source := (chartAt (Vec d) p).map_target hz
  filter_upwards [continuousAt_snd.eventually ((chartAt (Vec d) p).open_source.eventually_mem hs)]
    with y hy'
  exact (test_reg _ _ _).continuous.continuousAt.comp (coord_regular hy').continuousAt

end Rays

end RobustWave
