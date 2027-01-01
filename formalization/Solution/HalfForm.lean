module

public import Solution.HalfRegularity
public import Solution.PieceSobolev

/-! Evaluation of the elliptic form on a zero extension and a compactly supported smooth test. The restriction in the right-hand integral is exactly the original bounded piece. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions Matrix NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {l L c : ℝ} {K : ℝ≥0} {ν : EuclideanSpace ℝ ι}


omit [DecidableEq ι] in
theorem form_zero_extension {Ω' : Opens (EuclideanSpace ℝ ι)} (hsub : Ω ≤ Ω')
    (u : W1p0 μ Ω 2) (φ : 𝓓(Ω', ℝ)) :
    energyFormH1 a 0 0 (W1p0.extendByZeroL hsub u).val (W1p.ofTestFunctionₗ μ Ω' 2 φ) =
      ∫ x in Ω, matrixBilinearForm (a x) (gradient (⇑φ) x) (W1p.gradient u.val x) ∂μ := by
  rw [energyFormH1_zero_zero_eq_setIntegral,W1p0.gradient_extendByZeroL,
    W1p.gradient_ofTestFunctionₗ]
  refine Eq.trans (integral_congr_ae ?_)
    (setIntegral_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
      (fun x v ↦ matrixBilinearForm (a x) (gradient (⇑φ) x) v) (fun x ↦ map_zero _)
      (W1p.gradient u.val))
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
  rw [hx]

theorem form_seq {F : ℕ → W1p0 μ Ω 2} {w : W1p0 μ Ω 2}
    (hF : Tendsto F atTop (𝓝 w))
    (ha : UniformlyEllipticOn univ a l L)
    (hK : LipschitzWith K (fun x ↦ matrixBilinearForm (a x))) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun j ↦ energyFormH1 a 0 0 (F j).val (W1p.ofTestFunctionₗ μ Ω 2 φ))
      atTop (𝓝 (energyFormH1 a 0 0 w.val (W1p.ofTestFunctionₗ μ Ω 2 φ))) := by
  have hcoeff := memLp_energyIntegrand_of_continuous (mu := μ)
    (fun x ↦ ha.opNorm_matrixBilinearForm_le (mem_univ x)) hK.continuous Ω
  simp_rw [← energyFormH1L_apply hcoeff]
  have h₁ : Tendsto (fun j ↦ (F j).val) atTop (𝓝 w.val) :=
    (continuous_subtype_val.tendsto _).comp hF
  have h₂ : Continuous (fun v ↦ energyFormH1L hcoeff v (W1p.ofTestFunctionₗ μ Ω 2 φ)) :=
    (energyFormH1L hcoeff).continuous.clm_apply continuous_const
  exact (h₂.tendsto w.val).comp h₁

def upper (m : ℕ) : Opens (Vec (m+1)) := ⟨half m,half_open m⟩

theorem mem_upper {m : ℕ} (x : Vec (m+1)) : x ∈ upper m ↔ 0 < ⟪x,axis 0⟫ := by
  change 0 < x 0 ↔ _
  simp [axis,EuclideanSpace.inner_single_right]

theorem axis_ne_zero {d : ℕ} (i : Fin d) : axis i ≠ 0 := by
  intro h
  have h' := congrArg (fun u : Vec d ↦ u i) h
  simp [axis] at h'

end RobustWave
