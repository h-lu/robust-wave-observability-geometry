module

public import Solution.WallMultiplier
public import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-! A smooth Dirichlet function has purely normal differential at the wall. This uses the one-constraint Lagrange multiplier theorem on a regular local zero level. -/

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

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {a g r : X → ℝ} {ρ : Vec d → ℝ}

omit [IsManifold (Iₑ d) ∞ X] in
theorem DefinesWall.zero_level (hρ : DefinesWall B x ρ) :
    let c := chartAt (Vec d) x
    ∀ᶠ z in 𝓝 (c x), ρ z = 0 → c.symm z ∈ frontier B.D := by
  let c := chartAt (Vec d) x
  have hc := c.open_target.mem_nhds (mem_chart_target _ x)
  have hd := (hρ.1.continuous_fderiv (by simp)).continuousAt.eventually_ne hρ.2.2.1
  filter_upwards [hc,hd,hρ.2.2.2.eventually_nhds] with z hz hn he hz'
  refine ⟨subset_closure (he.self_of_nhds.mpr hz'.le),fun hi ↦ ?_⟩
  obtain ⟨v,hv⟩ := positive_direction hn
  have hm := (c.symm.continuousAt hz).eventually (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨s,hs,hs',hs''⟩ := ((ray_increases (hρ.1.differentiable (by simp) _) hv).and
    ((ray_tendsto z v).eventually (he.and hm))).exists
  exact (hs'.mp hs'').not_gt (hz' ▸ hs)

theorem wall_proportional (hρ : DefinesWall B x ρ) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a)
    (hz : ∀ q ∈ frontier B.D, a q = 0) (hx : x ∈ frontier B.D) :
    let c := chartAt (Vec d) x
    ∃ l : ℝ, fderiv ℝ (a ∘ c.symm) (c x) = l • fderiv ℝ ρ (c x) := by
  let c := chartAt (Vec d) x
  have he : IsLocalExtrOn (a ∘ c.symm) {z | ρ z = ρ (c x)} (c x) := by
    right
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hρ.zero_level] with z h h'
    have h0 : a (c.symm z) = 0 := hz _ (h' ((show ρ z = ρ (c x) from h).trans hρ.2.1))
    simp only [Function.comp_apply,h0,c.left_inv (mem_chart_source _ x),hz _ hx,le_refl]
  have h₁ := hρ.1.contDiffAt (x := c x)
  have h₂ := field_reg_at (mem_chart_source (Vec d) x) (ha x)
  obtain ⟨k,l,hn,h⟩ := he.exists_multipliers_of_hasStrictFDerivAt_1d
    (h₁.hasStrictFDerivAt (h₁.differentiableAt (by simp)).hasFDerivAt (by simp))
    (h₂.hasStrictFDerivAt (h₂.differentiableAt (by simp)).hasFDerivAt (by simp))
  have hl : l ≠ 0 := by
    intro h0
    rw [h0,zero_smul,add_zero] at h
    exact hn (Prod.ext ((smul_eq_zero.mp h).resolve_right hρ.2.2.1) h0)
  refine ⟨l⁻¹ * -k,?_⟩
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ hl]

theorem wall_gradient (hB : Admissible B) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a)
    (hz : ∀ q ∈ frontier B.D, a q = 0) (hx : x ∈ frontier B.D) (g : X → ℝ) :
    gradDot B a g x = normalD B a x * normalD B g x := by
  let c := chartAt (Vec d) x
  let σ := wallLevel B x
  have hd := hB.wallLevel_defines hx
  obtain ⟨l,hl⟩ := wall_proportional hd ha hz hx
  have hp := sharp_pos B (mem_chart_target _ x) hd.2.2.1
  have hh := dual_symm B (mem_chart_target _ x) (fderiv ℝ σ (c x)) (fderiv ℝ (g ∘ c.symm) (c x))
  simp only [gradDot,normalD,unitOut,normalScale,chartGrad,map_smul,hl,smul_apply,smul_eq_mul]
  rw [hh]
  have hp' := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [Real.sq_sqrt hp.le]
  exact mul_right_comm _ _ _

end RobustWave
