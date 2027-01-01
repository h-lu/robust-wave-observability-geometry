module

public import Solution.FourierBudget

/-! Spacetime slices of the common majorant. Square integrability on slabs and Tonelli including the almost-everywhere time integrability used at fixed frequency. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}

theorem strip_int {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Vec d → E} (hF : Continuous F) (hS : IsCompact S)
    (h : ∀ t, ∀ x ∉ S, F (t,x) = 0) (b : ℝ) :
    Integrable F (slab volume b) := by
  rw [slab,Measure.restrict_prod_eq_prod_univ]
  have hs : Function.support F ⊆ (univ : Set ℝ) ×ˢ S :=
    fun p hp ↦ ⟨mem_univ _,Classical.byContradiction fun hn ↦ hp (h p.1 p.2 hn)⟩
  rw [← integrableOn_iff_integrable_of_support_subset hs,IntegrableOn,
    Measure.restrict_restrict (MeasurableSet.univ.prod hS.measurableSet),prod_inter_prod,
    univ_inter,inter_univ]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod hS)

structure Strip (u : ℝ × Vec d → ℂ) : Prop where
  reg : Sm u
  supp : ∃ S : Set (Vec d), IsCompact S ∧ ∀ t, ∀ x ∉ S, u (t,x) = 0

def mass (u : ℝ × Vec d → ℂ) (b : ℝ) := ∫ z, ‖u z‖^2 ∂slab volume b
def total (u : ℝ × Vec d → ℂ) (b : ℝ) (ξ : Vec d) := ∫ t in J b, env (part u t) ξ

theorem total_nn (u : ℝ × Vec d → ℂ) (b : ℝ) (ξ : Vec d) : 0 ≤ total u b ξ :=
  integral_nonneg fun _ ↦ env_nonneg _ _

namespace Strip

theorem slice (hu : Strip u) (t : ℝ) : Slice (part u t) := by
  obtain ⟨S,hS,h⟩ := hu.supp
  exact ⟨part_reg hu.reg _,part_support hS (P := univ) (fun s _ ↦ h s) (mem_univ t)⟩

theorem square (hu : Strip u) (b : ℝ) :
    Integrable (fun z ↦ ‖u z‖^2) (slab volume b) := by
  obtain ⟨S,hS,h⟩ := hu.supp
  exact strip_int (hu.reg.continuous.norm.pow 2) hS
    (fun t x hx ↦ by simp [h t x hx]) b

theorem spectrum_meas (hu : Strip u) :
    StronglyMeasurable (fun z : Vec d × ℝ ↦ 𝓕 (part u z.2) z.1) := by
  simp only [osc_fourier]
  have h : Continuous (fun z : (Vec d × ℝ) × Vec d ↦ osc z.1.1 z.2 * u (z.1.2,z.2)) := by
    have ho : Continuous (fun z : (Vec d × ℝ) × Vec d ↦ -2 * π * ⟪z.2,z.1.1⟫) := by fun_prop
    exact ((Complex.continuous_ofReal.comp ho).mul continuous_const).cexp.mul
      (hu.reg.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact h.stronglyMeasurable.integral_prod_right'

def profile (u : ℝ × Vec d → ℂ) (p : Vec d × ℝ) := env (part u p.2) p.1

theorem profile_meas (hu : Strip u) : StronglyMeasurable (profile u) := by
  let T (z : (Vec d × ℝ) × Vec d) := (z.1.1 - z.2,z.1.2)
  have hT : Continuous T := by unfold T; fun_prop
  exact (((weight_cont _).comp continuous_snd).stronglyMeasurable.mul
    ((hu.spectrum_meas.comp_measurable hT.measurable).norm.pow 2)).integral_prod_right'

theorem profile_int (hu : Strip u) (b : ℝ) :
    Integrable (profile u) ((volume : Measure (Vec d)).prod (volume.restrict (J b))) := by
  refine (integrable_prod_iff' hu.profile_meas.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun t ↦ (hu.slice t).env_budget.1,?_⟩
  refine ((hu.square b).integral_prod_left.const_mul (budget d)).congr ?_
  filter_upwards with t
  simp only [profile,Real.norm_of_nonneg (env_nonneg _ _),(hu.slice t).env_budget.2]
  rfl

theorem budget_time (hu : Strip u) (b : ℝ) :
    Integrable (total u b) ∧ (∫ ξ, total u b ξ) = budget d * mass u b ∧
      ∀ᵐ ξ, IntegrableOn (fun t ↦ env (part u t) ξ) (J b) := by
  have hi := hu.profile_int b
  refine ⟨hi.integral_prod_left,?_,hi.prod_right_ae⟩
  change (∫ ξ, ∫ t in J b, profile u (ξ,t)) = _
  rw [← integral_prod _ hi,integral_prod_symm _ hi,mass,slab,integral_prod _ (hu.square b),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ (hu.slice t).env_budget.2)

end Strip

end Aperture

end RobustWave
