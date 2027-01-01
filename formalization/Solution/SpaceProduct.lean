module

public import Solution.LorentzHessian
public import Solution.Reparametrize

/-! Product and scalar composition rules for the spatial Levi-Civita Hessian and its metric trace. -/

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

variable {f g : Vec d → ℝ} {q : ℝ → ℝ}

theorem hess_mul (B : Body d X) (p : X) (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v w : Vec d) :
    spaceHess B p y (f*g) v w =
      f y * spaceHess B p y g v w + g y * spaceHess B p y f v w +
      fderiv ℝ f y v * fderiv ℝ g y w + fderiv ℝ g y v * fderiv ℝ f y w := by
  have h₁ := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hd := (h₁.fun_mul (c2_direction hg w)).fun_add (h₂.fun_mul (c2_direction hf w))
  have he : (fun z ↦ fderiv ℝ (f*g) z w) =ᶠ[𝓝 y]
      (fun z ↦ f z * fderiv ℝ g z w + g z * fderiv ℝ f z w) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with z hf' hg'
    rw [fderiv_mul (hf'.differentiableAt (by norm_num)) (hg'.differentiableAt (by norm_num))]
    rfl
  rw [spaceHess,← c2_second (f := f*g) (hf.mul hg),he.fderiv_eq,hd.fderiv,
    fderiv_mul h₁.differentiableAt h₂.differentiableAt]
  simp only [spaceHess,ContinuousLinearMap.flip_apply,add_apply,smul_apply,smul_eq_mul]
  ring

theorem hess_post (B : Body d X) (p : X) (hf : ContDiffAt ℝ 2 f y)
    (hq : ContDiffAt ℝ 2 q (f y)) (v w : Vec d) :
    spaceHess B p y (q ∘ f) v w =
      deriv q (f y) * spaceHess B p y f v w +
      deriv (deriv q) (f y) * (fderiv ℝ f y v * fderiv ℝ f y w) := by
  have h : DifferentiableAt ℝ (deriv q) (f y) :=
    ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  rw [spaceHess,← c2_second (hq.comp y hf),c2_chain hq hf,c2_second hf,
    post_deriv hq hf]
  simp only [spaceHess,fderiv_eq_deriv_mul,deriv_mul_const h]
  ring

theorem chartLap_mul (B : Body d X) (p : X) (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) :
    chartLap B p (f*g) y =
      f y * chartLap B p g y + g y * chartLap B p f y +
      fderiv ℝ f y (chartGrad B p g y) + fderiv ℝ g y (chartGrad B p f y) := by
  simp only [chartLap,metricTrace,hess_mul B p hf hg,chartGrad,sharp,map_sum,map_smul,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem chartLap_post (B : Body d X) (p : X) (hf : ContDiffAt ℝ 2 f y)
    (hq : ContDiffAt ℝ 2 q (f y)) :
    chartLap B p (q ∘ f) y =
      deriv q (f y) * chartLap B p f y +
      deriv (deriv q) (f y) * fderiv ℝ f y (chartGrad B p f y) := by
  simp only [chartLap,metricTrace,hess_post B p hf hq,chartGrad,sharp,map_sum,map_smul,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable [IsManifold (Iₑ d) ∞ X]

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {a k : X → ℝ}

theorem lap_mul (B : Body d X) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a)
    (hk : ContMDiff (Iₑ d) Iᵣ ∞ k) (x : X) :
    lap B (a*k) x = a x * lap B k x + k x * lap B a x + 2 * gradDot B a k x := by
  let c := chartAt (Vec d) x
  have hx := mem_chart_source (Vec d) x
  have ha' : ContDiffAt ℝ 2 (a ∘ c.symm) (c x) := (field_reg_at hx (ha x)).of_le (by simp)
  have hk' : ContDiffAt ℝ 2 (k ∘ c.symm) (c x) := (field_reg_at hx (hk x)).of_le (by simp)
  have he : (a*k) ∘ c.symm = (a ∘ c.symm) * (k ∘ c.symm) := rfl
  rw [lap_at_center B x (u := a*k) (ha'.mul hk'),he,chartLap_mul B x ha' hk',
    lap_at_center B x ha',lap_at_center B x hk',Function.comp_apply,Function.comp_apply,
    c.left_inv hx]
  change _ + gradDot B a k x + gradDot B k a x = _
  rw [gradDot_symm B k a]
  ring

theorem lap_post (B : Body d X) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a)
    (hq : ContDiff ℝ ∞ q) (x : X) :
    lap B (q ∘ a) x = deriv q (a x) * lap B a x +
      deriv (deriv q) (a x) * gradDot B a a x := by
  let c := chartAt (Vec d) x
  have hx := mem_chart_source (Vec d) x
  have ha' : ContDiffAt ℝ 2 (a ∘ c.symm) (c x) := (field_reg_at hx (ha x)).of_le (by simp)
  have hq' : ContDiffAt ℝ 2 q ((a ∘ c.symm) (c x)) := hq.contDiffAt.of_le (by simp)
  have he : (q ∘ a) ∘ c.symm = q ∘ (a ∘ c.symm) := rfl
  rw [lap_at_center B x (u := q ∘ a) (hq'.comp _ ha'),he,chartLap_post B x ha' hq',
    lap_at_center B x ha',Function.comp_apply,c.left_inv hx]
  rfl

theorem normalD_mul (B : Body d X) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a)
    (hk : ContMDiff (Iₑ d) Iᵣ ∞ k) (x : X) :
    normalD B (a*k) x = a x * normalD B k x + k x * normalD B a x := by
  let c := chartAt (Vec d) x
  have h := mem_chart_source (Vec d) x
  have he : (a*k) ∘ c.symm = (a ∘ c.symm) * (k ∘ c.symm) := rfl
  dsimp only [normalD]
  rw [he,fderiv_mul ((field_reg_at h (ha x)).differentiableAt (by simp))
      ((field_reg_at h (hk x)).differentiableAt (by simp)),
    add_apply,smul_apply,smul_apply,Function.comp_apply,Function.comp_apply,c.left_inv h,
    smul_eq_mul,smul_eq_mul]

end RobustWave
