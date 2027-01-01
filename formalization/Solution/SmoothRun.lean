module

public import TauCeti.Analysis.ODE.InitialCondition
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import Solution.Statement

/-! Smooth local evolution in a fixed vector space, extended using a compactly supported field. Only intervals inside the agreement region solve the prescribed system. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


theorem smooth_extension [FiniteDimensional ℝ E] {K : Set E} {f : E → F}
    (hk : IsCompact K) (hf : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, SmAt f y) :
    ∃ g, Sm g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  let U := interior {y | SmAt f y}
  have hs : K ⊆ U := fun x hx ↦ mem_interior_iff_mem_nhds.mpr (hf _ hx)
  obtain ⟨ψ,hψ,_,he,hc,ht⟩ := hk.exists_contDiff_cutoff_eventuallyEq_one isOpen_interior hs
  refine ⟨ψ • f,contDiff_iff_contDiffAt.mpr fun y ↦ ?_,hc.smul_right,?_⟩
  · by_cases hy : y ∈ tsupport ψ
    · exact hψ.contDiffAt.smul (show SmAt f y from interior_subset (ht hy))
    apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [hz]
  intro x hx
  filter_upwards [he x hx] with y hy
  simp [hy]

structure Run (v : E → E) (K : Set E) where
  V : E → E
  C : ℝ≥0
  lip : LipschitzWith C V
  smooth : Sm V
  same : ∀ x ∈ K, V =ᶠ[𝓝 x] v

theorem run_exists [FiniteDimensional ℝ E] {K : Set E} {v : E → E}
    (hk : IsCompact K) (hv : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, SmAt v y) : Nonempty (Run v K) := by
  obtain ⟨V,hV,hc,he⟩ := smooth_extension hk hv
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hV (by simp)
  exact ⟨⟨V,C,hC,hV,he⟩⟩

namespace Run
variable [CompleteSpace E] {v : E → E} {K : Set E} (A : Run v K)

def flow (x : E) (t : ℝ) : E := ODE.globalSolution A.V A.lip x t

theorem reg : Sm (Function.uncurry A.flow) := by
  change Sm (fun p : E × ℝ ↦ ODE.globalSolution A.V A.lip p.1 p.2)
  simpa using
    ODE.contDiff_globalSolution (n:=⊤) A.V A.lip (by simpa using A.smooth)

@[simp] theorem start (x : E) : A.flow x 0 = x := ODE.globalSolution_zero _ _ _

theorem advance (x : E) (t u : ℝ) : A.flow x (t+u) = A.flow (A.flow x t) u :=
  ODE.globalSolution_add _ _ _ _ _

theorem rate (x : E) (t : ℝ) : HasDerivAt (A.flow x) (A.V (A.flow x t)) t :=
  ODE.hasDerivAt_globalSolution _ _ _ _

theorem fixed {x : E} (hx : A.V x = 0) (t : ℝ) : A.flow x t = x := by
  have he := ODE.eq_globalSolution A.V A.lip (γ:=fun _ ↦ x) (fun s ↦ by
    rw [hx]; exact hasDerivAt_const s x)
  exact (congrFun he t).symm

theorem unique {γ : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, HasDerivAt γ (A.V (γ s)) s) :
    γ t = A.flow (γ 0) t :=
  ODE_solution_unique (v:=fun _ ↦ A.V) (fun _ ↦ A.lip)
    (fun s hs ↦ (h s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (h s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s _ ↦ (A.rate (γ 0) s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (A.rate (γ 0) s).hasDerivWithinAt)
    (A.start _).symm (right_mem_Icc.mpr ht)
end Run

end Rays

end RobustWave
