module

public import Solution.EnergyBalance
public import Mathlib.Analysis.ODE.Gronwall

/-! A two-sided Grönwall estimate for the shifted smooth energy, uniform in the number of components and using only the matrix operator norm on the slab. -/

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

theorem two_sided_growth {f g : ℝ → ℝ} {K b s t : ℝ}
    (hf : ∀ r ∈ J b, 0 ≤ f r) (hd : ∀ r ∈ J b, HasDerivAt f (g r) r)
    (hg : ∀ r ∈ J b, ‖g r‖ ≤ K * f r) (hs : s ∈ J b) (ht : t ∈ J b) :
    f t ≤ f s * Real.exp (K * |t - s|) := by
  rcases le_total s t with h|h
  · have hi : Icc s t ⊆ J b := Icc_subset_Icc hs.1 ht.2
    have h' : Ico s t ⊆ J b := Ico_subset_Icc_self.trans hi
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := f) (f' := g) (K := K) (ε := 0) (δ := ‖f s‖)
      (fun r hr ↦ (hd r (hi hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (h' hr)).hasDerivWithinAt) le_rfl
      (fun r hr ↦ by simpa [abs_of_nonneg (hf r (h' hr))] using hg r (h' hr))
      t ⟨h,le_rfl⟩
    simpa [gronwallBound_ε0,abs_of_nonneg (hf t ht),abs_of_nonneg (hf s hs),
      abs_of_nonneg (sub_nonneg.mpr h)] using hh
  have hi (r : ℝ) (hr : r ∈ Icc (-s) (-t)) : -r ∈ J b :=
    ⟨by linarith [hr.2,ht.1],by linarith [hr.1,hs.2]⟩
  have he (r : ℝ) (hr : r ∈ Icc (-s) (-t)) :
      HasDerivAt (fun y ↦ f (-y)) (-g (-r)) r := by
    simpa only [Function.comp_def,mul_neg_one] using
      (hd _ (hi r hr)).comp r (hasDerivAt_id' r).neg
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun y ↦ f (-y)) (f' := fun y ↦ -g (-y)) (K := K) (ε := 0) (δ := ‖f (-(-s))‖)
    (fun r hr ↦ (he r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (he r (Ico_subset_Icc_self hr)).hasDerivWithinAt) le_rfl
    (fun r hr ↦ by
      have hh' := hi r (Ico_subset_Icc_self hr)
      simpa [abs_of_nonneg (hf _ hh')] using hg _ hh')
    (-t) ⟨neg_le_neg h,le_rfl⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  simpa [gronwallBound_ε0,abs_of_nonneg (hf t ht),abs_of_nonneg (hf s hs),sub_eq_add_neg,add_comm]
    using hh

theorem shifted_cauchy {A : Vec n →L[ℝ] Vec n} {μ : ℝ} (hμ : 0 ≤ μ) (hA : ‖A‖ ≤ μ^2)
    (u p : Vec n) :
    ‖2 * ⟪p,μ^2 • u - A u⟫‖ ≤ 2 * μ * (μ^2 * ‖u‖^2 + ‖p‖^2) := by
  have h : ‖μ^2 • u - A u‖ ≤ 2 * μ^2 * ‖u‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    linarith [(A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg u))]
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg p))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  nlinarith [mul_nonneg hμ (sq_nonneg (μ * ‖u‖ - ‖p‖))]
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {μ : ℝ}

theorem StrongEquation.growth (hw : StrongEquation B b A w) (hB : Admissible B)
    (hb : 0 < b) (hμ : 0 ≤ μ) (ha : ∀ z ∈ J b ×ˢ B.D, ‖A z‖ ≤ μ^2)
    (hs : s ∈ J b) (ht : t ∈ J b) :
    smoothEnergy B μ w t ≤ smoothEnergy B μ w s * Real.exp (2 * μ * |t-s|) := by
  apply two_sided_growth (fun r _ ↦ smoothEnergy_nonneg B μ w r)
    (fun r hr ↦ hB.energy_balance μ hw.reg hw.boundary hb hr) _ hs ht
  intro r hr
  unfold smoothEnergy
  rw [← integral_const_mul]
  have hi := hB.vol_int ((hB.density_cont μ hw.reg).comp
    ((continuous_const (y := r)).prodMk continuous_id)).continuousOn
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [hB.volumeFacts.supported] with x hx
  dsimp only [Function.comp_apply,id_eq]
  rw [hw.shiftResidual_eq μ hr hx]
  exact (shifted_cauchy hμ (ha _ ⟨hr,interior_subset hx⟩) _ _).trans
    (mul_le_mul_of_nonneg_left (energyDensity_le B μ w (r,x)) (by positivity))

end RobustWave
