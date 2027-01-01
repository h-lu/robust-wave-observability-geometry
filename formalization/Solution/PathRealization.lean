module

public import Solution.CorePath

/-! Continuous energy and displacement states for all admitted representatives. The completion norm uses both limiting terms at every time, including both end faces. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {q : ℝ × X → ℝ}
open Core


omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] [NormedSpace ℝ E] in
theorem l2_toLp_tendsto {μ : Measure X} {f : ℕ → X → E} (hf : ∀ j, MemLp (f j) 2 μ)
    (hu : MemLp u 2 μ) (h : Tendsto (fun j ↦ l2 μ (f j - u)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (hf j).toLp (f j)) atTop (𝓝 (hu.toLp u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact h.congr fun j ↦ by rw [l2_eq_norm ((hf j).sub hu),MemLp.toLp_sub]

theorem PathH1Zero.realize (h : PathH1Zero B b w q) (hB : Admissible B) :
    ∃ F : ℝ → H₀ hB n, ContinuousOn F (J b) ∧
      ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] H₀.value hB n (F t) ∧
        ‖F t‖ ^ 2 = l2 B.vol (fun x ↦ w (t,x)) ^ 2 + l2 B.vol (fun x ↦ q (t,x)) ^ 2 := by
  obtain ⟨f,hf,hc,ha⟩ := h.core_seq hB
  let F := fun t ↦ limUnder atTop (fun j ↦ embed hB n (f j t))
  have htend : TendstoUniformlyOn (fun j t ↦ embed hB n (f j t)) F atTop (J b) :=
    hc.tendstoUniformlyOn_of_tendsto fun t ht ↦ (hc.cauchySeq ht).tendsto_limUnder
  refine ⟨F,htend.continuousOn (Frequently.of_forall hf),fun t ht ↦ ?_⟩
  have hw := h.1.slice ht
  have hq := h.2.1.slice ht
  have hv : Tendsto (fun j ↦ valL hB n (f j t)) atTop (𝓝 (hw.toLp _)) :=
    l2_toLp_tendsto (fun j ↦ (f j t).test.memLp hB.volumeFacts) hw (ha t ht).1
  have hg := l2_toLp_tendsto (fun j ↦ (f j t).test.memLp_gradSize hB) hq (ha t ht).2
  constructor
  · have ht' := (H₀.value hB n).continuous.continuousAt.tendsto.comp (htend.tendsto_at ht)
    simp only [Function.comp_def,H₀.value_embed] at ht'
    rw [tendsto_nhds_unique ht' hv]
    exact hw.coeFn_toLp.symm
  · rw [l2_eq_norm hw,l2_eq_norm hq]
    refine tendsto_nhds_unique ((htend.tendsto_at ht).norm.pow 2) ?_
    refine ((hv.norm.pow 2).add (hg.norm.pow 2)).congr fun j ↦ ?_
    rw [LinearIsometry.norm_map,norm_eq,h1,Real.sq_sqrt (by positivity),
      valL_norm,l2_eq_norm ((f j t).test.memLp_gradSize hB)]

theorem Energy.realize {p : ℝ × X → Vec n} (h : Energy B b A w p q) (hB : Admissible B) :
    ∃ (U : ℝ → H₀ hB n) (P : ℝ → Lp (Vec n) 2 B.vol),
      ContinuousOn U (J b) ∧ ContinuousOn P (J b) ∧
      ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] H₀.value hB n (U t) ∧
        (fun x ↦ p (t,x)) =ᵐ[B.vol] P t ∧
        eNorm B w p q t = Real.sqrt (‖U t‖ ^ 2 + ‖P t‖ ^ 2) := by
  obtain ⟨U,hU,hu⟩ := h.1.realize hB
  obtain ⟨P,hP,hp⟩ := h.2.1.2
  refine ⟨U,P,hU,hP,fun t ht ↦ ⟨(hu t ht).1,hp t ht,?_⟩⟩
  rw [eNorm,l2_norm_of_rep (hp t ht),(hu t ht).2,add_right_comm]

theorem Weak.realize {v : ℝ → (X → Vec n) → ℝ} (h : Weak B b A w v) (hB : Admissible B) :
    ∃ (U : ℝ → Lp (Vec n) 2 B.vol) (P : ℝ → H₀ hB n),
      ContinuousOn U (J b) ∧ ContinuousOn P (J b) ∧
      ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] U t ∧
        (∀ g : Core hB n, ⟪P t,embed hB n g⟫ = v t g.rep) ∧
        xNorm B w v t = Real.sqrt (‖U t‖ ^ 2 + ‖P t‖ ^ 2) := by
  obtain ⟨P,hP,hp⟩ := h.2.1.realize hB
  obtain ⟨U,hU,hu⟩ := h.1.2
  refine ⟨U,P,hU,hP,fun t ht ↦ ⟨hu t ht,(hp t ht).2,?_⟩⟩
  rw [xNorm,l2_norm_of_rep (hu t ht),(hp t ht).1]

end RobustWave
