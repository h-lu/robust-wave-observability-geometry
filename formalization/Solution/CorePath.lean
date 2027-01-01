module

public import Solution.NegativeSpace

/-! Uniform approximants in the precise path topology of PathH1Zero. The pointwise embedding is continuous on the closed interval. -/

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

theorem Core.embed_continuousOn {f : ℝ → Core hB n} (h : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (he : ∀ t ∈ J b, (f t).rep = fun x ↦ w (t,x)) :
    ContinuousOn (fun t ↦ embed hB n (f t)) (J b) := by
  intro t ht
  let U := fun z : ℝ × X ↦ w z - w (t,z.2)
  have hu : ContMDiff (Iₛ d) (Iₑ n) ∞ U :=
    h.sub ((space_reg h t).comp contMDiff_snd)
  have hq := hB.cont_path (hB.gradLength_continuous hu) b
  have hg := (((hB.cont_path hu.continuous b).l2_continuous.pow 2).add
    (hq.l2_continuous.pow 2)).sqrt t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hz : gradLength B U ∘ (fun x ↦ (t,x)) = 0 := by
    change gradSize B (fun x ↦ w (t,x) - w (t,x)) = 0
    simpa using! (funext (gradSize_zero (n := n) B) : gradSize B (0 : X → Vec n) = 0)
  have hz' : l2 B.vol (fun x ↦ gradLength B U (t,x)) = 0 := by
    change l2 B.vol (gradLength B U ∘ (fun x ↦ (t,x))) = _
    simp [hz,l2]
  have ht0 : l2 B.vol (fun x ↦ U (t,x)) = 0 := by simp [U,l2]
  unfold ContinuousWithinAt at hg
  simp only [Pi.add_apply,Pi.pow_apply,hz',ht0] at hg
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,Real.sqrt_zero] at hg
  apply hg.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← map_sub,LinearIsometry.norm_map,norm_eq,rep_sub,he s hs,he t ht]
  rfl

theorem Core.embed_dist_le (u v : Core hB n) :
    dist (embed hB n u) (embed hB n v) ≤ l2 B.vol (u.rep - v.rep) +
      l2 B.vol (gradSize B (u.rep - v.rep)) := by
  rw [dist_eq_norm,← map_sub,LinearIsometry.norm_map,norm_eq,rep_sub,h1]
  have h₁ := l2_nonneg B.vol (u.rep-v.rep)
  have h₂ := l2_nonneg B.vol (gradSize B (u.rep-v.rep))
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg h₁ h₂,by nlinarith [mul_nonneg h₁ h₂]⟩

theorem PathH1Zero.core_seq (h : PathH1Zero B b w q) (hB : Admissible B) :
    ∃ f : ℕ → ℝ → Core hB n,
      (∀ j, ContinuousOn (fun t ↦ embed hB n (f j t)) (J b)) ∧
      UniformCauchySeqOn (fun j t ↦ embed hB n (f j t)) atTop (J b) ∧
      ∀ t ∈ J b, Tendsto (fun j ↦ l2 B.vol ((f j t).rep - fun x ↦ w (t,x))) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ l2 B.vol (gradSize B (f j t).rep - fun x ↦ q (t,x))) atTop (𝓝 0) := by
  classical
  obtain ⟨u,hu,he⟩ := h.2.2
  let f : ℕ → ℝ → Core hB n := fun j t ↦
    if ht : t ∈ J b then ofTest hB ((hu j).2 t ht) else 0
  have hf : ∀ j t, t ∈ J b → (f j t).rep = u j t := fun j t ht ↦ by
    simp [f,ht]
  refine ⟨f,fun j ↦ embed_continuousOn (w := Function.uncurry (u j)) (hu j).1 (hf j),?_,?_⟩
  · rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := he (ε/3) (by positivity)
    refine ⟨N,fun j hj k hk t ht ↦ lt_of_le_of_lt (embed_dist_le _ _) ?_⟩
    rw [hf j t ht,hf k t ht]
    let W := fun x ↦ w (t,x)
    have h₁ : MemLp W 2 B.vol := h.1.slice ht
    have h₂ := l2_sub_triangle ((((hu j).2 t ht).memLp hB.volumeFacts).sub h₁)
      ((((hu k).2 t ht).memLp hB.volumeFacts).sub h₁)
    rw [sub_sub_sub_cancel_right] at h₂
    have hj' := hN j hj t ht
    have hk' := hN k hk t ht
    have h₃ : l2 B.vol (u j t - W) < ε / 3 := hj'.1
    have h₄ : l2 B.vol (u k t - W) < ε / 3 := hk'.1
    linarith only [h₂,h₃,h₄,hj'.2.2 k hk]
  intro t ht
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := he ε hε
    refine ⟨N,fun j hj ↦ ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l2_nonneg _ _),hf j t ht]
    exact (hN j hj t ht).1
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := he ε hε
    refine ⟨N,fun j hj ↦ ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (l2_nonneg _ _),hf j t ht]
    exact (hN j hj t ht).2.1

end RobustWave
