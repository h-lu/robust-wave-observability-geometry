module

public import Solution.ShellSum

/-! Removing the Carleman weight on a fixed open neighborhood of the contact. Both measurements retain the same target neighborhood. -/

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

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem power_germ (B : Body d X) (he : a =ᶠ[𝓝 z] g) :
    power B a z = power B g z := by
  have hh : (fun x ↦ a (z.1,x)) =ᶠ[𝓝 z.2] (fun x ↦ g (z.1,x)) :=
    he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  rw [power,power,(dt_germ he).eq_of_nhds,dot,dot,gradDot_congr_left B hh,
    gradDot_symm,gradDot_congr_left B hh]

namespace EdgeWeight
variable (P : EdgeWeight C χ)

def target (P : EdgeWeight C χ) := core χ ∩ {x | -P.δ/2 < C.φ x}

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem target_mem : z ∈ P.target :=
  ⟨center_core _,show -P.δ/2 < C.φ z by rw [C.zero]; linarith [P.pos]⟩

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem target_open : IsOpen P.target :=
  isOpen_interior.inter (isOpen_lt continuous_const C.pos.reg.continuous)

theorem target_scalar (hB : Admissible B) (hs : 1 ≤ s) (ha : Reg d a) (en : Bool) :
    Real.exp (-(P.δ*s)) * (∫ x in P.target, scalarDensity B en a x ∂slab B.vol b) ≤
      gain B b s C.φ (cut χ a) en := by
  let f := fun x ↦ wt s C.φ x * (s^3 * cut χ a x^2 +
    if en then s*power B (cut χ a) x else 0)
  have hh := cut_reg χ ha
  have h1 := (N_int hB b s C.pos.reg hh).const_mul (s^3)
  have h2 := (D_int hB b s C.pos.reg hh).const_mul s
  have hi : Integrable f (slab B.vol b) := by
    cases en
    · simpa [f,mul_left_comm (s^3)] using! h1
    exact hB.slab_int b (f := f) ((wt_reg C.pos.reg s).continuous.mul
      ((continuous_const.mul (hh.continuous.pow 2)).add
      (continuous_const.mul (power_reg hB hh).continuous)))
  have he : (∫ x, f x ∂slab B.vol b) = gain B b s C.φ (cut χ a) en := by
    unfold gain N D
    cases en
    · simp only [f,Bool.false_eq_true,ite_false,add_zero,← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    simp only [ite_true]
    rw [← integral_const_mul,← integral_const_mul,← integral_add h1 h2]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [f]; ring)
  have hp : 0 ≤ᵐ[slab B.vol b] f := by
    filter_upwards with x
    refine mul_nonneg (wt_nonneg _ _ _) (add_nonneg (by positivity) ?_)
    split
    · exact mul_nonneg (by linarith) (power_nonneg _ _ _)
    exact le_rfl
  rw [← he,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := P.target) hi hp)
  refine integral_mono_ae ((hB.slab_int b (scalar_cont hB en ha)).integrableOn.const_mul _)
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem P.target_open.measurableSet] with x hx
  have hx' : -P.δ/2 < C.φ x := hx.2
  have hχ : cut χ a =ᶠ[𝓝 x] a := by
    filter_upwards [core_one hx.1] with y hy
    simp [show χ y = 1 from hy]
  have hwt : Real.exp (-(P.δ*s)) ≤ wt s C.φ x := by
    rw [wt,e,sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  dsimp only [f,scalarDensity]
  rw [hχ.eq_of_nhds,power_germ B hχ]
  have ht := power_nonneg B a x
  exact mul_le_mul hwt
    (add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs))
      (by split <;> first | exact le_mul_of_one_le_left ht hs | exact le_rfl))
    (by split <;> positivity) (wt_nonneg _ _ _)

theorem target_bound (hB : Admissible B) (hs : 1 ≤ s)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (en : Bool) :
    Real.exp (-(P.δ*s))*mass B b en w P.target ≤ mainTerm B b s C.φ χ w en := by
  rw [← scalar_mass hB b en hw,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ P.target_scalar hB hs (RellichField.component hw i) en

end EdgeWeight
end Lorentz

end RobustWave
