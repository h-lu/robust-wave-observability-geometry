module

public import Solution.Reparametrize
public import Solution.Quadratic
public import Solution.Critical

/-! Convexification at the contact point. One small parameter controls both the quadratic loss and exponential weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

def expTest (r s : ℝ) := Real.exp (r*s) - 1

theorem expTest_smooth (r : ℝ) : ContDiff ℝ ∞ (expTest r) :=
  ((contDiff_const.mul contDiff_id).exp).sub contDiff_const

@[simp] theorem expTest_zero (r : ℝ) : expTest r 0 = 0 := by simp [expTest]

theorem expTest_negative {r s : ℝ} (hr : 0 < r) (hs : s < 0) : expTest r s < 0 :=
  sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hr hs))

theorem expTest_deriv (r s : ℝ) : deriv (expTest r) s = Real.exp (r*s) * r := by
  unfold expTest
  simpa using ((((hasDerivAt_id' s).const_mul r).exp).sub_const 1).deriv

theorem expTest_second (r : ℝ) : deriv (deriv (expTest r)) 0 = r^2 := by
  simp only [funext (expTest_deriv r)]
  simpa [sq] using ((((hasDerivAt_id' (0:ℝ)).const_mul r).exp).mul_const r).deriv

variable {a : ℝ × Vec d} {u : ℝ × Vec d → ℝ}

theorem quadraticPart_hess (B : Body d X) (p : X) (hu : ContDiffAt ℝ 2 u a)
    (v : ℝ × Vec d) : hess B p (quadraticPart u a) a v v = hess B p u a v v := by
  rw [hess,hess,quadraticPart_second hu,quadraticPart_diff hu]

def strictModel (u : ℝ × Vec d → ℝ) (a : ℝ × Vec d) (δ : ℝ) :=
  vary (-δ) (quadraticPart u a) (penalty a)

theorem strictModel_smooth (u : ℝ × Vec d → ℝ) (a : ℝ × Vec d) (δ : ℝ) :
    ContDiff ℝ ∞ (strictModel u a δ) :=
  (quadraticPart_smooth u a).add (contDiff_const.mul (penalty_smooth a))

@[simp] theorem strictModel_center (u : ℝ × Vec d → ℝ) (a : ℝ × Vec d) (δ : ℝ) :
    strictModel u a δ a = 0 := by simp [strictModel,vary,penalty]

theorem strictModel_deriv (hu : ContDiffAt ℝ 2 u a) (δ : ℝ) :
    fderiv ℝ (strictModel u a δ) a = fderiv ℝ u a := by
  apply ContinuousLinearMap.ext
  intro v
  rw [strictModel,vary_diff ((quadraticPart_smooth u a).differentiable (by simp) _)
    ((penalty_smooth a).differentiable (by simp) _),quadraticPart_diff hu,penalty_critical]
  simp

theorem strictModel_hess (B : Body d X) (p : X) (hu : ContDiffAt ℝ 2 u a) (δ : ℝ)
    (v : ℝ × Vec d) : hess B p (strictModel u a δ) a v v =
      hess B p u a v v - δ * hess B p (penalty a) a v v := by
  rw [strictModel,vary_hess B p ((quadraticPart_smooth u a).contDiffAt.of_le (by simp))
    ((penalty_smooth a).contDiffAt.of_le (by simp)),quadraticPart_hess B p hu,neg_mul,sub_eq_add_neg]

theorem penalty_norm (a x : ℝ × Vec d) : ‖x-a‖^2 ≤ penalty a x := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  unfold penalty
  rcases le_total ‖x.1 - a.1‖ ‖x.2 - a.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,Real.norm_eq_abs,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem strictModel_below (hu : ContDiffAt ℝ 2 u a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 a, x ≠ a → u x ≤ u a → strictModel u a δ x < 0 := by
  filter_upwards [quadraticPart_error hu (half_pos hδ)] with x hx
  intro hn hl
  have hb := (abs_le.mp hx).1
  have hh := mul_le_mul_of_nonneg_left (penalty_norm a x) (half_pos hδ).le
  unfold strictModel vary
  linarith [mul_pos hδ (penalty_pos hn)]

variable [IsManifold (Iₑ d) ∞ X]

/-- The two open alternatives at δ=0 cover the full unit sphere. On the
tangent directions the original Hessian is positive. On the other directions
the square of the differential supplies a strict margin. -/
theorem Admissible.tangent_gain (hB : Admissible B)
    (ha : a.2 ∈ (chartAt (Vec d) p).target) (hu : ContDiffAt ℝ 2 u a)
    (ht : ∀ v, gForm B p a.2 v v = 1 → fderiv ℝ u a (1,v) = 0 →
      0 < hess B p u a (1,v) (1,v)) :
    ∃ δ : ℝ, 0 < δ ∧ LightAt B p (expTest δ⁻¹ ∘ strictModel u a δ) a := by
  let U := fun v : Vec d ↦ ((1:ℝ),v)
  let A := fun (r : ℝ) (v : Vec d) ↦ hess B p u a (U v) (U v) -
    r * hess B p (penalty a) a (U v) (U v)
  let P := fun r v ↦ 0 < A r v ∨ 0 < r * A r v + (fderiv ℝ u a (U v))^2
  have hp : ∀ᶠ r in 𝓝 (0:ℝ), ∀ v, gForm B p a.2 v v = 1 → P r v := by
    apply hB.eventually_unit (r := fun _ ↦ a.2) continuousAt_const ha
    intro v hv
    have hc : ContinuousAt (fun w : ℝ × Vec d ↦ U w.2) (0,v) :=
      continuousAt_const.prodMk_nhds continuousAt_snd
    have h1 := hB.hess_cont (z := fun _ ↦ a) continuousAt_const ha hc hc hu
    have h2 := hB.hess_cont (z := fun _ ↦ a) continuousAt_const ha hc hc
      ((penalty_smooth a).contDiffAt.of_le (by simp))
    have hA : ContinuousAt (fun w : ℝ × Vec d ↦ A w.1 w.2) (0,v) :=
      h1.sub (continuousAt_fst.mul h2)
    by_cases h : fderiv ℝ u a (U v) = 0
    · have h0 : 0 < A 0 v := by simpa [A,U] using ht v hv h
      exact (hA.eventually (lt_mem_nhds h0)).mono fun _ h ↦ .inl h
    · have hD := (fderiv ℝ u a).continuous.continuousAt.comp hc
      have h0 : 0 < 0 * A 0 v + (fderiv ℝ u a (U v))^2 := by simpa using sq_pos_of_ne_zero h
      exact (((continuousAt_fst.mul hA).add (hD.pow 2)).eventually (lt_mem_nhds h0)).mono
        fun _ h ↦ .inr h
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hg⟩ := (hpos.and (hp.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,?_⟩
  intro v hv
  have hh : 0 < δ * A δ v + (fderiv ℝ u a (U v)) ^ 2 := by
    rcases hg v hv with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hδ h) (sq_nonneg _)
    exact h
  rw [post_hess B p ((expTest_smooth δ⁻¹).contDiffAt.of_le (by simp))
    ((strictModel_smooth u a δ).contDiffAt.of_le (by simp)),strictModel_center,
    expTest_second,expTest_deriv,mul_zero,Real.exp_zero,one_mul,strictModel_deriv hu,
    strictModel_hess B p hu]
  change 0 < δ⁻¹ ^ 2 * (fderiv ℝ u a (U v))^2 + δ⁻¹ * A δ v
  refine (div_pos hh (sq_pos_of_pos hδ)).trans_eq ?_
  field_simp
  ring

end RobustWave
