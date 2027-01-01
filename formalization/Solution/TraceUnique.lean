module

public import Solution.WallTests
public import Solution.PrimitiveZero
public import Solution.PrefixPair

/-! Uniqueness of the L² trace. Smooth tests first separate each vector-valued time primitive in the boundary space. Lebesgue differentiation then separates all times up to a null set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

theorem wall_sep (hB : Admissible B) (hb : -b ≤ b) (hw : MemLp w 2 (slab B.area b))
    (h : ∀ φ : X → Vec n, ContMDiff (Iₑ d) (Iₑ n) ∞ φ → ∀ t ∈ J b,
      prefixPair B.area b t w φ = 0) : w =ᵐ[slab B.area b] 0 := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have : IsFiniteMeasure (timeVol b) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨_,D,_⟩ := exists_hilbertBasis ℝ (Lp (Vec n) 2 B.area)
  obtain ⟨W,hW,he,hn⟩ := section_exists (μ := timeVol b) D hw
  have hi := hW.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hz : W =ᵐ[timeVol b] 0 := by
    refine past_zero hb hi fun t ht ↦ compact_test_ext (d := d) hB.wall_compact hB.area_ae _ ?_
    intro φ hφ a ha
    have hm := integrable_L2_pair hw (slab_memLp hB.wall_compact hB.area_ae
      (hφ.continuous.comp continuous_snd).continuousOn 2)
    exact (pair_prefix ht (v := φ) hm hi he ha.symm).symm.trans (h φ hφ t ht)
  exact (l2_eq_zero_iff hw).mp (hn.symm.trans ((l2_eq_zero_iff hW).mpr hz))

theorem NormalTrace.unique {h g : ℝ × X → Vec n}
    (hh : NormalTrace B b A w q h) (hg : NormalTrace B b A w q g)
    (hB : Admissible B) (hb : -b ≤ b) : h =ᵐ[slab B.area b] g := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have he : ∀ φ : X → Vec n, ContMDiff (Iₑ d) (Iₑ n) ∞ φ → ∀ t ∈ J b,
      prefixPair B.area b t (h-g) φ = 0 := by
    intro φ hφ t ht
    have hm := slab_memLp (b := b) hB.wall_compact hB.area_ae
      (hφ.continuous.comp continuous_snd).continuousOn 2
    have hi := (integrable_L2_pair hh.1 hm).mono_measure (prefix_le_slab B.area ht)
    have hj := (integrable_L2_pair hg.1 hm).mono_measure (prefix_le_slab B.area ht)
    simp only [prefixPair,Pi.sub_apply,inner_sub_left]
    simp only [Function.comp_apply] at hi hj
    rw [integral_sub hi hj,sub_eq_zero]
    exact add_left_cancel ((hh.2 φ hφ _ ht).symm.trans (hg.2 φ hφ _ ht))
  filter_upwards [wall_sep hB hb (hh.1.sub hg.1) he] with z hz
  exact sub_eq_zero.mp hz

end RobustWave
