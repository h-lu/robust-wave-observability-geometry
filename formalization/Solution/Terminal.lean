module

public import Solution.DataEstimate
public import Solution.TrialPrice

/-! The loss of observation under removal of the terminal interval. The bound is uniform over one fixed multiplier ball. -/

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
variable {a C : ℝ} {O : Set X} {W : Set (ℝ × X)} {v' : ℝ → (X → Vec n) → ℝ}
    {G : ℝ → Lp (Vec n) 2 B.vol} {r : ℝ × X → Vec n}

section
variable {Y : Type*} [MeasurableSpace Y] {D : Type*} [NormedAddCommGroup D] {u : Y → D}
    {S U₁ U₂ : Set Y} {μ : Measure Y}

theorem l2_split (hu : MemLp u 2 μ) (hS : MeasurableSet S) (h₁ : S ∩ U₁ ⊆ U₂)
    {U₃ : Set Y} (h₂ : Sᶜ ∩ U₁ ⊆ U₃) :
    l2 (μ.restrict U₁) u ≤ l2 (μ.restrict U₂) u + l2 (μ.restrict U₃) u := by
  have h := l2_triangle ((hu.restrict U₁).indicator hS.nullMeasurableSet) ((hu.restrict U₁).indicator hS.compl.nullMeasurableSet)
  rw [show S.indicator u + Sᶜ.indicator u = u by
    funext x; by_cases hx : x ∈ S <;> simp [hx]] at h
  apply h.trans
  unfold l2
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.compl.nullMeasurableSet,
    Measure.restrict_restrict hS,Measure.restrict_restrict hS.compl]
  exact add_le_add (l2_restrict_mono h₁ hu) (l2_restrict_mono h₂ hu)
end

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem firstPart_exact (μ : Measure X) [SFinite μ] (h : a ≤ b) (O : Set X) (w : ℝ × X → Vec n) :
    l2 ((slab μ a).restrict (J a ×ˢ O)) (w ∘ RobustWave.firstPart a b) =
      l2 ((slab μ b).restrict (Icc (-b) (firstTime a b a) ×ˢ O)) w := by
  have he := firstPart_preserves μ a b a O
  rw [slab_cylinder,l2,← (firstPart a b).measurableEmbedding.eLpNorm_map_measure,J,
    he.map_eq,slab_eq,Measure.restrict_restrict_of_subset]
  · rfl
  exact prod_mono (Icc_subset_Icc le_rfl (by unfold firstTime;linarith)) (subset_univ _)

theorem Weak.terminal_l2 (hw : Weak B b A w v) (hB : Admissible B)
    (hV : InBall B b M A) (hM : 0 ≤ M) (hs : s ∈ J b) :
    l2 ((slab B.vol b).restrict (Icc s b ×ˢ B.D)) w ≤
      Real.sqrt (b-s) * (shortFactor b M * xNorm B w v (-b)) := by
  have h₁ : -b ∈ J b := ⟨le_rfl,hs.1.trans hs.2⟩
  have h₂ : b ∈ J b := ⟨h₁.2,le_rfl⟩
  obtain ⟨U,Z,F,h,he⟩ := hw.hilbert hB hV hM
  rw [(he _ h₁).2]
  obtain ⟨hu,hu'⟩ := hw.1.local_average hB.volumeFacts hs h₂
  have hS := shortFactor_nonneg b M
  have hsb : 0 ≤ b-s := sub_nonneg.mpr hs.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hsb,← hu',← Real.volume_real_Icc_of_le hs.2,← smul_eq_mul,
    ← setIntegral_const]
  refine setIntegral_mono_on hu (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc ?_
  intro t ht
  have ht' : t ∈ J b := ⟨hs.1.trans ht.1,ht.2⟩
  rw [l2_norm_of_rep (h.repr t ht')]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.initial hM ht') _

theorem Weak.cut_terminal (hw : Weak B b A w v) (hB : Admissible B)
    (hV : InBall B b M A) (hM : 0 ≤ M) (ha : 0 ≤ a) (hab : a ≤ b) (ho : O ⊆ B.D) :
    l2 ((slab B.vol b).restrict (J b ×ˢ O)) w ≤
      l2 ((slab B.vol a).restrict (J a ×ˢ O)) (w ∘ RobustWave.firstPart a b) +
      Real.sqrt (2*(b-a)) * (shortFactor b M * xNorm B w v (-b)) := by
  have := hB.volumeFacts.finite
  let s := firstTime a b a
  have hs : s ∈ J b := firstTime_maps hab (right_mem_Icc.mpr (by linarith))
  rw [firstPart_exact B.vol hab O w,show 2*(b-a) = b-s by
    unfold s firstTime; ring]
  refine le_trans ?_ (add_le_add le_rfl (hw.terminal_l2 hB hV hM hs))
  apply l2_split hw.1.1 (measurableSet_Iic (a := s) |>.prod (MeasurableSet.univ (α := X)))
  · exact fun _ hz ↦ ⟨⟨hz.2.1.1,hz.1.1⟩,hz.2.2⟩
  intro z hz
  exact ⟨⟨le_of_not_ge fun he ↦ hz.1 ⟨he,mem_univ _⟩,hz.2.1.2⟩,ho hz.2.2⟩

end RobustWave
