module

public import Solution.BoundedTest
public import Solution.EllipticExtension
public import TauCeti.Analysis.PDE.Regularity.HalfSpace

/-! The precise half-space test used for the chart pieces. Derive a genuine L² right-hand side from a bound on compactly supported tests, and then invoke second-order boundary regularity. -/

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
theorem weak_source_of_bound
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (μ.restrict Ω))
    (u : W1p0 μ Ω 2) (C : ℝ)
    (h : ∀ φ : 𝓓(Ω, ℝ), |energyFormH1 a 0 0 u.val (W1p.ofTestFunctionₗ μ Ω 2 φ)| ≤
      C * ‖testFunctionLp (mu := μ) 2 φ‖) :
    ∃ f : Lp ℝ 2 (μ.restrict Ω), IsWeakSolutionDirichlet a 0 0 f u := by
  let F := (energyFormH1L hcoeff u.val).toLinearMap.comp (W1p.ofTestFunctionₗ μ Ω 2)
  have he (φ : 𝓓(Ω, ℝ)) :
      F φ = energyFormH1 a 0 0 u.val (W1p.ofTestFunctionₗ μ Ω 2 φ) :=
    energyFormH1L_apply hcoeff _ _
  obtain ⟨f,hf⟩ := inner_repr_of_bound (testFunctionLpₗ μ Ω 2) F C
    (fun φ ↦ by rw [he,testFunctionLpₗ_apply]; exact h φ)
  refine ⟨f,(isWeakSolutionDirichlet_iff_forall_testFunction hcoeff f u).mpr fun φ ↦ ?_⟩
  rw [← he,hf,testFunctionLpₗ_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
  simp [hx,mul_comm]

theorem half_regular_of_bound
    (hν : ν ≠ 0) (hΩ : ∀ x, x ∈ Ω ↔ c < ⟪x,ν⟫)
    (ha : UniformlyEllipticOn univ a l L)
    (hK : LipschitzWith K (fun x ↦ matrixBilinearForm (a x)))
    (u : W1p0 μ Ω 2) (C : ℝ)
    (h : ∀ φ : 𝓓(Ω, ℝ), |energyFormH1 a 0 0 u.val (W1p.ofTestFunctionₗ μ Ω 2 φ)| ≤
      C * ‖testFunctionLp (mu := μ) 2 φ‖) :
    ∃ U : Wkp μ Ω 2 2, Wkp.lowerOrder 1 U = u.val := by
  have hcoeff := memLp_energyIntegrand_of_continuous (mu := μ)
    (fun x ↦ ha.opNorm_matrixBilinearForm_le (mem_univ x)) hK.continuous Ω
  obtain ⟨f,hf⟩ := weak_source_of_bound hcoeff u C h
  exact (ha.mono_set (subset_univ (Ω : Set _))).exists_lowerOrder_eq_of_halfSpace
    hν hΩ hK.lipschitzOnWith hf

end RobustWave
