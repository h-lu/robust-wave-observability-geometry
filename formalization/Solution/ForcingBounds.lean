module

public import Solution.TargetMass

/-! The potential bound is used only on the aggregated vector norm. The residual is included on the entire slab. -/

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

variable {L : ℝ}

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] in
theorem wt_le (hs : 0 ≤ s) (h : φ z ≤ L) :
    wt s φ z ≤ Real.exp (2*L*s) := by
  rw [wt,e,sq,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h hs])

theorem focus_le (hB : Admissible B) (hφ : Reg d φ) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hs : 0 ≤ s) (hL : ∀ x ∈ J b ×ˢ B.D, φ x ≤ L)
    (χ : SmoothBumpFunction (Iₛ d) z) (M : ℝ) :
    focus B b s φ χ (waveOp B w) ≤ 2*M^2*focus B b s φ χ w +
      2*Real.exp (2*L*s)*defect B b M w := by
  have h1 := (focus_int hB hφ hw b s χ).const_mul (2*M^2)
  have h2 := (hB.slab_int b (f := fun x ↦ excess B M w x^2)
    ((excess_cont hB M hw).pow 2)).const_mul (2*Real.exp (2*L*s))
  unfold focus defect
  rw [← integral_const_mul,← integral_const_mul,← integral_add h1 h2]
  refine integral_mono_ae (focus_int hB hφ (hB.waveOp_reg hw) b s χ) (h1.add h2) ?_
  filter_upwards [slab_mem hB b] with x hx
  have h0 := wt_nonneg s φ x
  have h3 : wt s φ x * χ x^2 ≤ Real.exp (2*L*s) :=
    (mul_le_of_le_one_right h0 (sq01 ⟨χ.nonneg,χ.le_one⟩)).trans (wt_le hs (hL x hx))
  linarith only [mul_le_mul_of_nonneg_left (forcing_bound B M w x) (mul_nonneg h0 (sq_nonneg (χ x))),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg (excess B M w x))]

namespace EdgeWeight
variable (P : EdgeWeight C χ)

theorem low_high (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hs : 0 ≤ s) (hL : ∀ x ∈ J b ×ˢ B.D, P.θ x ≤ L) (en : Bool) :
    (∫ x, wt s P.θ x * volumeDensity B en w x ∂slab B.vol b) ≤
      Real.exp (2*L*s)*mass B b en w P.A + Real.exp (-(2*P.δ*s))*mass B b en w univ := by
  have hi := hB.slab_int b (bulk_cont hB en hw)
  have h1 := (hi.indicator P.compact.measurableSet).const_mul (Real.exp (2*L*s))
  have h2 := hi.const_mul (Real.exp (-(2*P.δ*s)))
  rw [mass,mass,Measure.restrict_univ,← integral_indicator P.compact.measurableSet,
    ← integral_const_mul,← integral_const_mul,← integral_add h1 h2]
  have h3 : Integrable (fun x ↦ wt s P.θ x * volumeDensity B en w x) (slab B.vol b) :=
    hB.slab_int _ ((wt_reg P.reg s).continuous.mul (bulk_cont hB en hw))
  refine integral_mono_ae h3 (h1.add h2) ?_
  filter_upwards [slab_mem hB b] with x hx
  have hp := bulk_pos B en w x
  by_cases ha : x ∈ P.A
  · rw [indicator_of_mem ha]
    exact (mul_le_mul_of_nonneg_right (wt_le hs (hL x hx)) hp).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hp))
  rw [indicator_of_notMem ha,mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_right _ hp
  rw [wt,P.low x ha,e,sq,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem away_le (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hs : 0 ≤ s) (hL : ∀ x ∈ J b ×ˢ B.D, P.θ x ≤ L) (en : Bool) (M : ℝ) :
    away B b s P.θ w en ≤ (1+2*M^2)*
      (Real.exp (2*L*s)*mass B b en w P.A + Real.exp (-(2*P.δ*s))*mass B b en w univ) +
      2*Real.exp (2*L*s)*defect B b M w := by
  have hi := P.low_high hB hw hs hL en
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) le_rfl)
  have h1 := (hB.slab_int b (f := fun x ↦ wt s P.θ x * volumeDensity B en w x)
    ((wt_reg P.reg s).continuous.mul (bulk_cont hB en hw))).const_mul (1+2*M^2)
  have h2 := (hB.slab_int b (f := fun x ↦ excess B M w x^2)
    ((excess_cont hB M hw).pow 2)).const_mul (2*Real.exp (2*L*s))
  rw [defect,← integral_const_mul,← integral_const_mul,← integral_add h1 h2]
  refine integral_mono_ae (away_int hB P.reg hw b s en) (h1.add h2) ?_
  filter_upwards [slab_mem hB b] with x hx
  have hw' := wt_nonneg s P.θ x
  linarith only [mul_le_mul_of_nonneg_left (forcing_bound B M w x) hw',
    mul_le_mul_of_nonneg_left (bulk_le B en w x) (mul_nonneg hw' (sq_nonneg M)),
    mul_le_mul_of_nonneg_right (wt_le hs (hL x hx)) (sq_nonneg (excess B M w x))]

end EdgeWeight
end Lorentz

end RobustWave
