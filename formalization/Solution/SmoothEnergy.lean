module

public import Solution.MixedSpatial
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Shifted energy in §3.1 on arbitrary smooth Dirichlet paths. Differentiate through the volume integral using a compact bound obtained locally in time. -/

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

def energyDensity (B : Body d X) (μ : ℝ) (w : ℝ × X → Vec n) (z : ℝ × X) :=
  μ ^ 2 * ‖w z‖ ^ 2 + ‖dt w z‖ ^ 2 + jointPair B w w z

def energyRate (B : Body d X) (μ : ℝ) (w : ℝ × X → Vec n) (z : ℝ × X) :=
  μ ^ 2 * (2 * ⟪w z,dt w z⟫) + 2 * ⟪dt w z,dt (dt w) z⟫ + 2 * jointPair B (dt w) w z

def smoothEnergy (B : Body d X) (μ : ℝ) (w : ℝ × X → Vec n) (t : ℝ) :=
  ∫ x, energyDensity B μ w (t,x) ∂B.vol

theorem energyDensity_le (B : Body d X) (μ : ℝ) (w : ℝ × X → Vec n) (z : ℝ × X) :
    μ ^ 2 * ‖w z‖ ^ 2 + ‖dt w z‖ ^ 2 ≤ energyDensity B μ w z := by
  unfold energyDensity jointPair
  rw [← gradSize_sq B]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem energyDensity_nonneg (B : Body d X) (μ : ℝ) (w : ℝ × X → Vec n) (z : ℝ × X) :
    0 ≤ energyDensity B μ w z := (by positivity : 0 ≤ μ ^ 2 * ‖w z‖ ^ 2 + ‖dt w z‖ ^ 2).trans
      (energyDensity_le B μ w z)

theorem smoothEnergy_nonneg (B : Body d X) (μ : ℝ) (w : ℝ × X → Vec n) (t : ℝ) :
    0 ≤ smoothEnergy B μ w t :=
  integral_nonneg fun _ ↦ energyDensity_nonneg B μ w _

theorem Admissible.density_cont (hB : Admissible B) (μ : ℝ) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) :
    Continuous (energyDensity B μ w) :=
  ((continuous_const.mul (hw.continuous.norm.pow 2)).add
    ((dt_reg hw).continuous.norm.pow 2)).add (hB.jointPair_continuous hw hw)

theorem Admissible.rate_cont (hB : Admissible B) (μ : ℝ) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) :
    Continuous (energyRate B μ w) := by
  have hd := dt_reg hw
  exact ((continuous_const.mul (continuous_const.mul
    (hw.continuous.inner (𝕜 := ℝ) hd.continuous))).add (continuous_const.mul
      (hd.continuous.inner (𝕜 := ℝ) (dt_reg hd).continuous))).add
        (continuous_const.mul (hB.jointPair_continuous hd hw))

theorem energyDensity_deriv (B : Body d X) (μ : ℝ) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (x : X) (t : ℝ) : HasDerivAt (fun s ↦ energyDensity B μ w (s,x)) (energyRate B μ w (t,x)) t := by
  have h := (((time_hasDeriv hw t x).norm_sq.const_mul (μ^2)).add
    (time_hasDeriv (dt_reg hw) t x).norm_sq).add (jointPair_deriv B hw hw x t)
  have he : jointPair B w (dt w) (t,x) = jointPair B (dt w) w (t,x) :=
    congrFun (gradPair_symm B (fun y ↦ w (t,y)) (fun y ↦ dt w (t,y))) x
  rw [he,← two_mul] at h
  exact h

theorem dt_test (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0) (hb : 0 < b) (ht : t ∈ J b) :
    Test B (fun x ↦ dt w (t,x)) := by
  refine ⟨space_reg (dt_reg hw) t,?_⟩
  intro x hx
  have hu := uniqueDiffOn_Icc (show -b < b by linarith) t ht
  exact UniqueDiffWithinAt.eq_deriv _ hu (time_hasDeriv hw t x).hasDerivWithinAt
    ((hasDerivAt_const t (0 : Vec n)).hasDerivWithinAt.congr
      (fun s hs ↦ hz s hs x hx) (hz t ht x hx))

variable [T2Space X] [BorelSpace X]

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.deriv_integral (hB : Admissible B) {f g : ℝ × X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x t, HasDerivAt (fun r ↦ f (r,x)) (g (t,x)) t) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ x, f (r,x) ∂B.vol) (∫ x, g (t,x) ∂B.vol) t := by
  have := hB.volumeFacts.finite
  have hc (s : ℝ) : Integrable (fun x ↦ f (s,x)) B.vol :=
    hB.vol_int (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod hB.2.1).exists_bound_of_continuousOn
    hg.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ f (s,x)) (F' := fun s x ↦ g (s,x)) (bound := fun _ ↦ C)
    (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1))
    (.of_forall fun s ↦ (hc s).aestronglyMeasurable) (hc t)
    (hB.vol_int (hg.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn).aestronglyMeasurable
    (hB.volumeFacts.ae_mem.mono fun x hx s hs ↦ hC (s,x) ⟨hs,hx⟩) (integrable_const _)
    (.of_forall fun x s _ ↦ hd x s)).2

theorem Admissible.energy_deriv (hB : Admissible B) (μ : ℝ)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (t : ℝ) :
    HasDerivAt (smoothEnergy B μ w) (∫ x, energyRate B μ w (t,x) ∂B.vol) t :=
  hB.deriv_integral (hB.density_cont μ hw) (hB.rate_cont μ hw) (energyDensity_deriv B μ hw) t

end RobustWave
