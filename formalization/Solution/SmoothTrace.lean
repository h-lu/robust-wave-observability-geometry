module

public import Solution.MultiplierSlice

/-! The uniform L² normal derivative estimate for arbitrary smooth Dirichlet fields. The equation is kept as an explicit residual in the original spacetime measure. -/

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

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
namespace RellichField
variable (R : RellichField B)

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]


theorem integrated (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0) (hb : 0 < b) :
    R.c * l2 (slab B.area b) (traceD B w) ^ 2 ≤ R.value w b - R.value w (-b) +
      2*R.K * (∫ t in J b, smoothEnergy B 1 w t) + l2 (slab B.vol b) (waveOp B w) ^ 2 := by
  have := hB.volumeFacts.finite
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have hw' := hB.traceD_memLp hw b
  have hf := (hB.cont_path (hB.waveOp_reg hw).continuous b).1
  have h₁ := hB.slab_int b (R.pairingRate_cont hB hw)
  have h₂ := hB.slab_int b (hB.density_cont 1 hw)
  have hv := hw'.norm.integrable_sq.const_mul R.c
  have hu := (h₁.fun_add (h₂.const_mul (2*R.K))).fun_add hf.norm.integrable_sq
  have he : (∫ t in J b, smoothEnergy B 1 w t) =
      ∫ z, energyDensity B 1 w z ∂slab B.vol b := (integral_prod _ h₂).symm
  rw [he,← R.rate_integral hB hw hb,l2_sq hw',l2_sq hf,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁ (h₂.const_mul (2*R.K)),← integral_add (h₁.fun_add (h₂.const_mul (2*R.K)))
      hf.norm.integrable_sq]
  erw [integral_prod _ hv,integral_prod _ hu]
  exact integral_mono_ae hv.integral_prod_left hu.integral_prod_left
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦ R.slice hB hw hz hb ht)

theorem trace_bound (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0) (hb : 0 < b)
    {Z : ℝ} (hZ : ∀ t ∈ J b, smoothEnergy B 1 w t ≤ Z) :
    R.c * l2 (slab B.area b) (traceD B w) ^ 2 ≤
      (2*R.K*(1+volume.real (J b))) * Z + l2 (slab B.vol b) (waveOp B w) ^ 2 := by
  have := hB.volumeFacts.finite
  have hp := zero_le_one.trans R.one
  have he := R.integrated hB hw hz hb
  refine he.trans (add_le_add ?_ le_rfl)
  have hh : (∫ t in J b, smoothEnergy B 1 w t) ≤ volume.real (J b) * Z := by
    have h₀ := hB.slab_int b (hB.density_cont 1 hw)
    have hi : Integrable (fun _ : ℝ ↦ Z) (volume.restrict (J b)) := by
      have : IsFiniteMeasure (volume.restrict (J b)) :=
        isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
      exact integrable_const Z
    have h := integral_mono_ae (f := smoothEnergy B 1 w) h₀.integral_prod_left hi
      ((ae_restrict_mem measurableSet_Icc).mono hZ)
    rwa [setIntegral_const,smul_eq_mul] at h
  have hi (t) (ht : t ∈ J b) :=
    (R.value_bound hB hw t).trans (mul_le_mul_of_nonneg_left (hZ _ ht) hp)
  linarith only [(abs_le.mp (hi b ⟨by linarith,le_rfl⟩)).2,
    (abs_le.mp (hi (-b) ⟨le_rfl,by linarith⟩)).1,mul_le_mul_of_nonneg_left hh hp]

end RellichField

end RobustWave
