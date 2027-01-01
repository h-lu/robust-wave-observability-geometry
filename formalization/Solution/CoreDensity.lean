module

public import Solution.TestCore
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! L² density with respect to the actual volume follows by testing against arbitrary compactly supported smooth functions in the open interior. -/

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


theorem Test.of_smul_interior {g : X → ℝ} (hg : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ g)
    (hs : tsupport g ⊆ interior B.D) (c : Vec n) : Test B (fun x ↦ g x • c) := by
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℝ c).contMDiff.comp hg,fun x hx ↦ ?_⟩
  have hx0 : g x = 0 := by
    by_contra h
    exact hx.2 (hs (subset_tsupport g h))
  simp only [hx0,zero_smul]

variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {u v w : X → Vec n}


theorem Core.dense_valL (hB : Admissible B) (n : ℕ) : DenseRange (valL hB n) := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  have := hB.volumeFacts.finite
  change Dense (↑(LinearMap.range (valL hB n)) : Set (Lp (Vec n) 2 B.vol))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have hi : Integrable f B.vol := (Lp.memLp f).integrable (by norm_num)
  have hz : ∀ᵐ x ∂B.vol, x ∈ interior B.D → f x = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (Iₑ d)
      hi.integrableOn.locallyIntegrableOn
    intro g hg _ hs
    obtain ⟨C,hC⟩ := hB.volumeFacts.compact.exists_bound_of_continuousOn hg.continuous.continuousOn
    have hgf : Integrable (fun x ↦ g x • f x) B.vol :=
      hi.bdd_smul C hg.continuous.aestronglyMeasurable (hB.volumeFacts.ae_mem.mono hC)
    refine ext_inner_left ℝ fun c ↦ ?_
    rw [inner_zero_right,← integral_inner hgf]
    let u := Core.ofTest hB (Test.of_smul_interior hg hs c)
    have h := (Submodule.mem_orthogonal _ _).mp hf _ (LinearMap.mem_range_self _ u)
    rw [L2.inner_def] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [u.valL_ae] with x hx
    rw [hx]
    change ⟪c,g x • f x⟫ = ⟪g x • c,f x⟫
    rw [real_inner_smul_left,real_inner_smul_right]
  apply Lp.ext
  filter_upwards [hz,hB.volumeFacts.supported,Lp.coeFn_zero (E := Vec n) 2 B.vol] with x hx hx' h0
  exact (hx hx').trans h0.symm

end RobustWave
