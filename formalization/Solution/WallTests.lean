module

public import Solution.CoreDensity
public import Solution.ContinuousPath
public import Solution.SlabPair

/-! Smooth unrestricted spatial tests separate L² fields for any finite measure supported on the compact wall. -/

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

variable {μ : Measure X} [IsFiniteMeasure μ] {K : Set X}

theorem compact_test_ext (hK : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (f : Lp (Vec n) 2 μ)
    (h : ∀ φ : X → Vec n, ContMDiff (Iₑ d) (Iₑ n) ∞ φ →
      ∀ a : Lp (Vec n) 2 μ, a =ᵐ[μ] φ → ⟪f,a⟫ = 0) : f = 0 := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  have hi : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hz : ∀ᵐ x ∂μ, x ∈ (univ : Set X) → f x = 0 := by
    apply isOpen_univ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (Iₑ d)
      hi.integrableOn.locallyIntegrableOn
    intro g hg _ _
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
    have hgf : Integrable (fun x ↦ g x • f x) μ :=
      hi.bdd_smul C hg.continuous.aestronglyMeasurable (hs.mono hC)
    refine ext_inner_left ℝ fun c ↦ ?_
    rw [inner_zero_right,← integral_inner hgf]
    have hgc : ContMDiff (Iₑ d) (Iₑ n) ∞ (fun x ↦ g x • c) :=
      (ContinuousLinearMap.toSpanSingleton ℝ c).contMDiff.comp hg
    have ha := (lp_compact_support hK hs hgc.continuous.continuousOn 2).coeFn_toLp
    rw [← h _ hgc _ ha,real_inner_comm _ f,← pair_L2 ha.symm (Filter.EventuallyEq.refl _ _)]
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_smul_left,real_inner_smul_right]
  apply Lp.ext
  filter_upwards [hz,Lp.coeFn_zero (E := Vec n) 2 μ] with x hx h0
  exact (hx (mem_univ _)).trans h0.symm

end RobustWave
