module

public import Solution.WeakApproximation

/-! From uniform convergence of the spatial L² slices to convergence in the full product space and on every observation subset. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E]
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

section Limits
variable {R : Type*} [MeasurableSpace R] {μ : Measure R} {f : ℕ → R → E} {g : R → E}

theorem restriction_limit (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j ↦ l2 μ (f j-g)) atTop (𝓝 0)) (A : Set R) :
    Tendsto (fun j ↦ l2 (μ.restrict A) (f j)) atTop (𝓝 (l2 (μ.restrict A) g)) := by
  have ha := tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := 0)) h
    (fun j ↦ l2_nonneg (μ.restrict A) (f j-g))
    (fun j ↦ l2_mono Measure.restrict_le_self ((hf j).sub hg))
  have hb := (l2_toLp_tendsto (fun j ↦ (hf j).restrict A) (hg.restrict A) ha).norm
  simp_rw [← l2_eq_norm] at hb
  exact hb

variable [InnerProductSpace ℝ E] [SFinite μ] {f₁ : ℕ → ℝ × R → E} {g₁ : ℝ × R → E}
    {p₁ : ℕ → ℝ → Lp E 2 μ} {q₁ : ℝ → Lp E 2 μ}

theorem slab_limit (hf : ∀ j, MemLp (f₁ j) 2 (slab μ b)) (hg : MemLp g₁ 2 (slab μ b))
    (hp : ∀ j, ∀ t ∈ J b, (fun x ↦ f₁ j (t,x)) =ᵐ[μ] p₁ j t)
    (hq : ∀ t ∈ J b, (fun x ↦ g₁ (t,x)) =ᵐ[μ] q₁ t)
    (h : TendstoUniformlyOn p₁ q₁ atTop (J b)) :
    Tendsto (fun j ↦ l2 (slab μ b) (f₁ j-g₁)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (timeVol b) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let u := fun j t ↦ ∫ x, ‖(f₁ j-g₁) (t,x)‖^2 ∂μ
  have hu (j) (t) (ht : t ∈ J b) : u j t = dist (q₁ t) (p₁ j t)^2 := by
    have hi := ((Lp.memLp _).ae_eq (hp j t ht).symm).sub ((Lp.memLp _).ae_eq (hq t ht).symm)
    rw [dist_comm,← l2_dist (hp j t ht) (hq t ht),l2_sq hi]
    rfl
  have ht : Tendsto (fun j ↦ ∫ t, u j t ∂timeVol b) atTop (𝓝 (∫ _t, (0:ℝ) ∂timeVol b)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := u) (fun _ ↦ (1:ℝ))
      (.of_forall fun j ↦ ((hf j).sub hg).norm.integrable_sq.integral_prod_left.aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with j hj
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hu _ _ ht,Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ dist_nonneg (hj _ ht).le
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [hu _ _ ht,dist_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
      ((tendsto_const_nhds (x := q₁ t)).dist (h.tendsto_at ht)).pow 2
  simp only [integral_zero] at ht
  have ht' := ht.sqrt
  rw [Real.sqrt_zero] at ht'
  refine ht'.congr fun j ↦ ?_
  rw [← Real.sqrt_sq (l2_nonneg (slab μ b) (f₁ j-g₁)),l2_sq ((hf j).sub hg),
    slab,integral_prod _ ((hf j).sub hg).norm.integrable_sq]

end Limits

theorem PathH1Zero.len_ae {g : ℝ × X → ℝ} {y : H}
    (h : PathH1Zero B b w g) (ht : t ∈ J b)
    (hu : (fun x ↦ w (t,x)) =ᵐ[B.vol] T y) :
    (fun x ↦ g (t,x)) =ᵐ[B.vol] H₀.len hB n y := by
  obtain ⟨f,_,hc,ha⟩ := h.core_seq hB
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq ht)
  have hw := h.1.slice ht
  have hq := h.2.1.slice ht
  have hv : Tendsto (fun j ↦ valL hB n (f j t)) atTop (𝓝 (hw.toLp _)) :=
    l2_toLp_tendsto (fun j ↦ (f j t).test.memLp hB.volumeFacts) hw (ha t ht).1
  have hg : Tendsto (fun j ↦ Core.len hB n (f j t)) atTop (𝓝 (hq.toLp _)) :=
    l2_toLp_tendsto (fun j ↦ (f j t).test.memLp_gradSize hB) hq (ha t ht).2
  have hval := (T).continuous.continuousAt.tendsto.comp hz
  have hlen := (H₀.len_lip hB n).continuous.continuousAt.tendsto.comp hz
  simp only [Function.comp_def,H₀.value_embed,H₀.len_embed] at hval hlen
  have he : z = y := H₀.value_injective hB n <|
    (tendsto_nhds_unique hval hv).trans (Lp.ext (hw.coeFn_toLp.trans hu))
  rw [← he,tendsto_nhds_unique hlen hg]
  exact hq.coeFn_toLp.symm

end RobustWave
