module

public import Solution.Terminal

/-! Restriction with a common left endpoint in the translated coordinates. A bounded representative extends the shorter potential without changing the essential bound. -/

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

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem InBall.extend_left (hV : InBall B a M A) (hM : 0 ≤ M) (b : ℝ) :
    ∃ V : Potential X n, InBall B b M V ∧
      V ∘ RobustWave.firstPart a b =ᵐ[slab B.vol a] A := by
  let f := hV.1.mk A
  let S := {z | ‖f z‖ ≤ M}
  have hf : StronglyMeasurable f := hV.1.stronglyMeasurable_mk
  have hs : MeasurableSet S := measurableSet_le hf.norm.measurable measurable_const
  refine ⟨S.indicator f ∘ (RobustWave.firstPart a b).symm,
    ⟨((hf.indicator hs).comp_measurable (RobustWave.firstPart a b).symm.measurable).aestronglyMeasurable,
      Eventually.of_forall (fun z ↦ ?_)⟩,?_⟩
  · rw [Function.comp_apply]
    by_cases hx : (RobustWave.firstPart a b).symm z ∈ S
    · rw [indicator_of_mem hx]
      exact hx
    rw [indicator_of_notMem hx,norm_zero]
    exact hM
  filter_upwards [hV.1.ae_eq_mk,hV.2] with z hz he
  have hz' : f z = A z := hz.symm
  have hsz : z ∈ S := show ‖f z‖ ≤ M by rwa [hz']
  simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply,indicator_of_mem hsz,hz']

theorem cut_absorb {x y Q R : ℝ} (hx : 0 ≤ x)
    (h : x ≤ C*(y+Q*(R*x))) (he : C*Q*R ≤ 1/2) : x ≤ 2*C*y := by
  linarith only [h,mul_le_mul_of_nonneg_right he hx]

theorem XEstimate.initial_short (h : XEstimate B b (J b ×ˢ O) A C)
    (hB : Admissible B) (hv : InBall B b M A) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ha : 0 < a) (hab : a ≤ b) (ho : O ⊆ B.D)
    (hsmall : C * Real.sqrt (2*(b-a)) * shortFactor b M ≤ 1/2)
    {A' : Potential X n} (heq : A ∘ firstPart a b =ᵐ[slab B.vol a] A') :
    InitialEstimate hB a (J a ×ˢ O) A' (2*C) := by
  intro y p
  obtain ⟨w,r,q,_,hw,_,hy,hp,_⟩ := hv.energy_exists hB (ha.trans_le hab) hM y p
  have := hB.volumeFacts.finite
  have hh := hw.weak hB.volumeFacts
  refine ⟨_,_,(hh.firstPart hab).congr_potential heq,?_,?_,?_⟩
  · simpa only [Function.comp_apply,firstPart_apply,firstTime_left] using! hy
  · intro f
    rw [Function.comp_apply,firstTime_left]
    exact pair_L2 hp f.valL_ae.symm
  rw [xNorm_firstPart]
  exact cut_absorb (Real.sqrt_nonneg _) ((h _ _ hh).trans (mul_le_mul_of_nonneg_left
    (hh.cut_terminal hB hv hM ha.le hab ho) hC)) hsmall

theorem OneBall.shorten_to (hB : Admissible B) (ho : O ⊆ B.D)
    (hM : 0 ≤ M) (hC : 0 < C)
    (h : ∀ A : Potential X n, InBall B b M A → XEstimate B b (J b ×ˢ O) A C)
    (ha : 0 < a) (hab : a ≤ b)
    (hsmall : C * Real.sqrt (2*(b-a)) * shortFactor b M ≤ 1/2) :
    OneBall B a (J a ×ˢ O) n M := by
  refine ⟨2*C,by positivity,fun A hv ↦ ?_⟩
  obtain ⟨V,hV,he⟩ := hv.extend_left hM b
  exact ((h _ hV).initial_short hB hV hM hC.le ha hab ho hsmall he).all hv hM
    (by linarith) (by positivity)

theorem OneBall.shorten (h : OneBall B b (J b ×ˢ O) n M) (hB : Admissible B)
    (ho : O ⊆ B.D) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ a ∈ Ioo (0:ℝ) b, OneBall B a (J a ×ˢ O) n M := by
  obtain ⟨C,hC,hh⟩ := h
  have hc : Continuous (fun a ↦ C * Real.sqrt (2*(b-a)) * shortFactor b M) := by fun_prop
  have he : C * Real.sqrt (2*(b-b)) * shortFactor b M < 1/2 := by norm_num
  have hs := (hc.continuousWithinAt (s := Iio b) (x := b)).eventually (gt_mem_nhds he)
  have ht' : ∀ᶠ a in 𝓝[<] b, 0 < a ∧ a < b := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb),self_mem_nhdsWithin] with a ha ht
    exact ⟨ha,ht⟩
  obtain ⟨a,ha,ha',ht⟩ := (hs.and ht').exists
  exact ⟨a,⟨ha',ht⟩,shorten_to hB ho hM hC hh ha' (le_of_lt ht) ha.le⟩

theorem Free.shorten (h : Free B b O n) (hB : Admissible B)
    (ho : O ⊆ B.D) (hb : 0 < b) :
    ∃ a ∈ Ioo (0:ℝ) b, Free B a O n := by
  have := hB.volumeFacts.finite
  obtain ⟨a,ha,h'⟩ := (free_iff_zero_ball.mp h).shorten hB ho hb le_rfl
  exact ⟨a,ha,free_iff_zero_ball.mpr h'⟩

end RobustWave
