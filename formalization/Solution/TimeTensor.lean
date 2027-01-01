module

public import Solution.ModeIVP
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Separated smooth time profiles and a Hilbert basis span the Hilbert-valued L² source space. The proof passes through simple functions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {ι E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {b : ℝ}

theorem closed_basis_mem (S : Submodule ℝ G) (hS : IsClosed (S : Set G))
    (D : HilbertBasis ι ℝ E) (L : E →L[ℝ] G) (h : ∀ i, L (D i) ∈ S) (x : E) :
    L x ∈ S := by
  refine hS.mem_of_tendsto ((L.continuous.tendsto _).comp
    (show Tendsto _ atTop (𝓝 x) from D.hasSum_repr x)) ?_
  filter_upwards with s
  rw [Function.comp_apply,map_sum]
  exact S.sum_mem fun i _ ↦ by rw [map_smul]; exact S.smul_mem _ (h i)

abbrev TimeL2 (b : ℝ) (G : Type*) [NormedAddCommGroup G] := Lp G 2 (timeVol b)

def timeTensor (b : ℝ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    TimeL2 b ℝ →L[ℝ] G →L[ℝ] TimeL2 b G :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).flip.compLpL₂ 2 (timeVol b)).flip

theorem timeTensor_ae (q : TimeL2 b ℝ) (x : G) :
    timeTensor b G q x =ᵐ[timeVol b] fun t ↦ q t • x :=
  ContinuousLinearMap.coeFn_compLp ((ContinuousLinearMap.lsmul ℝ ℝ).flip x) q

def timeProfile (b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :=
  (memLp_time hf.continuous b).toLp f

theorem profile_ae {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : G) :
    timeTensor b G (timeProfile b hf) x =ᵐ[timeVol b] fun t ↦ f t • x := by
  filter_upwards [timeTensor_ae (timeProfile b hf) x,(memLp_time hf.continuous b).coeFn_toLp]
    with t ht ht'
  exact ht.trans (congrArg (· • x) ht')

theorem indicator_tensor {s : Set ℝ} (hs : MeasurableSet s) (hμs : timeVol b s ≠ ⊤) (x : G) :
    timeTensor b G (indicatorConstLp 2 hs hμs (1:ℝ)) x = indicatorConstLp 2 hs hμs x := by
  apply Lp.ext
  filter_upwards [timeTensor_ae (indicatorConstLp 2 hs hμs (1:ℝ)) x,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1:ℝ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := x)] with t ht ht' he
  rw [ht,ht',he]
  by_cases h : t ∈ s <;> simp [h]

theorem closed_time_mem (S : Submodule ℝ G) (hS : IsClosed (S : Set G))
    (D : HilbertBasis ι ℝ E) (L : TimeL2 b E →L[ℝ] G)
    (h : ∀ i, ∀ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f),
      L (timeTensor b E (timeProfile b hf) (D i)) ∈ S)
    (F : TimeL2 b E) : L F ∈ S := by
  have h₁ (i : ι) (q : TimeL2 b ℝ) : L (timeTensor b E q (D i)) ∈ S := by
    let A := L.comp ((timeTensor b E).flip (D i))
    have : IsFiniteMeasure (timeVol b) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℝ)
      (μ := timeVol b) (p := 2) (by norm_num)
    refine closure_minimal (t := A ⁻¹' (S : Set G)) ?_ (hS.preimage A.continuous) (hd q)
    rintro q ⟨f,he,_,hf⟩
    rw [show q = timeProfile b hf from Lp.ext (he.trans (memLp_time hf.continuous b).coeFn_toLp.symm)]
    exact h i hf
  refine Lp.induction (by norm_num) (fun q ↦ L q ∈ S) ?_ ?_ (hS.preimage L.continuous) F
  · intro x s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst,← indicator_tensor]
    exact closed_basis_mem S hS D (L.comp (timeTensor b E _)) (fun i ↦ h₁ i _) x
  intro f g hf hg hd h₁ h₂
  rw [map_add]
  exact S.add_mem h₁ h₂

end RobustWave
