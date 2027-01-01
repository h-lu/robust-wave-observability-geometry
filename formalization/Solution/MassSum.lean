module

public import Solution.LocalReadings

/-! Scalar squares reassemble into the exact vector densities. No factor depending on the number of components is introduced. -/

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

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

variable {hB : Admissible B} {M : ℝ} {en : Bool} {W₀ : Set (ℝ × X)}
  {f₀ : Traj hB n}

def scalarDensity (B : Body d X) (en : Bool) (a : ℝ × X → ℝ) (x : ℝ × X) :=
  a x^2 + if en then power B a x else 0

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem scalar_cont (hB : Admissible B) (en : Bool) (ha : Reg d a) :
    Continuous (scalarDensity B en a) := by
  unfold scalarDensity
  cases en
  · simpa using! ha.continuous.pow 2
  exact (ha.continuous.pow 2).add (power_reg hB ha).continuous

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem scalar_sum (B : Body d X) (en : Bool) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (x : ℝ × X) :
    ∑ i, scalarDensity B en (compReal i w) x = volumeDensity B en w x := by
  have he := density_sum B hw 1 (fun _ ↦ 0) x
  cases en
  · simp only [volumeDensity,scalarDensity,Bool.false_eq_true,ite_false,add_zero,
      EuclideanSpace.real_norm_sq_eq]
    rfl
  simp only [weighted,density,e,mul_zero,Real.exp_zero,one_pow,one_mul] at he
  simp only [volumeDensity,scalarDensity,ite_true,add_comm (_ ^ 2) (power B _ x)]
  rw [← he]; ring

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem wave_sq_sum (B : Body d X) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (x : ℝ × X) : ∑ i, box B (compReal i w) x ^2 = ‖waveOp B w x‖^2 := by
  simp only [box_component B hw,neg_sq,EuclideanSpace.real_norm_sq_eq]

theorem wallMass_sum (hB : Admissible B) (b : ℝ) (G₀ : Set (ℝ × X))
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) :
    ∑ i, wallMass B b G₀ (compReal i w) = normalMass B b G₀ w := by
  unfold wallMass normalMass
  rw [← integral_finsetSum _ (fun i _ ↦ (trace_sq_int hB b (RellichField.component hw i)).integrableOn)]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [e,mul_zero,Real.exp_zero,one_pow,one_mul] using
    (wall_sum B hw 1 (fun _ ↦ 0) x).symm

theorem scalar_mass (hB : Admissible B) (b : ℝ) (en : Bool)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (A : Set (ℝ × X)) :
    ∑ i, (∫ x in A, scalarDensity B en (compReal i w) x ∂slab B.vol b) = mass B b en w A := by
  rw [← integral_finsetSum _ (fun i _ ↦ (hB.slab_int b (scalar_cont hB en
    (RellichField.component hw i))).integrableOn)]
  simp only [scalar_sum B en hw,mass]

def focus (B : Body d X) (b s : ℝ) (φ : ℝ × X → ℝ)
    (χ : SmoothBumpFunction (Iₛ d) z) (w : ℝ × X → Vec n) :=
  ∫ x, wt s φ x * χ x^2 * ‖w x‖^2 ∂slab B.vol b

theorem focus_int (hB : Admissible B) (hφ : Reg d φ)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (b s : ℝ) (χ : SmoothBumpFunction (Iₛ d) z) :
    Integrable (fun x ↦ wt s φ x * χ x^2 * ‖w x‖^2) (slab B.vol b) :=
  hB.slab_int b (((wt_reg hφ s).continuous.mul (χ.continuous.pow 2)).mul (hw.continuous.norm.pow 2))

theorem focus_sum (hB : Admissible B) (hφ : Reg d φ)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (b s : ℝ) (χ : SmoothBumpFunction (Iₛ d) z) :
    ∑ i, N B b s φ (cut χ (compReal i w)) = focus B b s φ χ w := by
  unfold N focus
  rw [← integral_finsetSum _ (fun i _ ↦ N_int hB b s hφ (cut_reg χ (RellichField.component hw i)))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cut_apply,mul_pow,← mul_assoc,← Finset.mul_sum,EuclideanSpace.real_norm_sq_eq]
  rfl

theorem focus_wave (hB : Admissible B) (hφ : Reg d φ)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (b s : ℝ) (χ : SmoothBumpFunction (Iₛ d) z) :
    ∑ i, N B b s φ (cut χ (box B (compReal i w))) = focus B b s φ χ (waveOp B w) := by
  unfold N focus
  rw [← integral_finsetSum _ (fun i _ ↦ N_int hB b s hφ
    (cut_reg χ (box_reg hB (RellichField.component hw i))))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cut_apply,mul_pow,← mul_assoc,← Finset.mul_sum,wave_sq_sum B hw]
end Lorentz

end RobustWave
