module

public import Solution.FreeLower
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution

/-! Uniform Fourier decay for smooth families on a compact parameter set with a common compact spatial support. -/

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

def weight (ξ : Vec d) := ((1+‖ξ‖)^(d+1))⁻¹

theorem weight_pos (ξ : Vec d) : 0 < weight ξ := by unfold weight; positivity
theorem weight_cont (d : ℕ) : Continuous (weight (d := d)) := by
  unfold weight
  have h : Continuous (fun x : Vec d ↦ (1+‖x‖)^(d+1)) := by fun_prop
  exact h.inv₀ (fun x ↦ pow_ne_zero _ (show 1+‖x‖ ≠ 0 by positivity))

theorem weight_int (d : ℕ) : Integrable (weight (d := d)) := by
  have h : (Module.finrank ℝ (Vec d) : ℝ) < ((d+1:ℕ):ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have he := integrable_one_add_norm (μ := (volume : Measure (Vec d))) h
  convert he using 1
  funext x
  rw [weight,Real.rpow_neg (by positivity),Real.rpow_natCast]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : Set E} {G : E × Vec d → F}

def part (G : E × Vec d → F) (p : E) (x : Vec d) := G (p,x)

theorem part_reg (hG : Sm G) (p : E) : Sm (part G p) :=
  hG.comp (contDiff_const.prodMk contDiff_id)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ F] in
theorem part_support (hS : IsCompact S) (h : ∀ p ∈ P, ∀ x ∉ S, part G p x = 0)
    {p : E} (hp : p ∈ P) : HasCompactSupport (part G p) := by
  apply HasCompactSupport.of_support_subset_isCompact hS
  exact fun x hx ↦ Classical.byContradiction fun h' ↦ hx (h p hp x h')

def diffX (G : E × Vec d → F) (z : E × Vec d) :=
  (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ E (Vec d))

theorem diffX_reg (hG : Sm G) : Sm (diffX G) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem part_diffX (hG : Sm G) (p : E) : part (diffX G) p = fderiv ℝ (part G p) := by
  funext y
  have h := ((hG.differentiable (by simp) (p,y)).hasFDerivAt.comp y
    ((hasFDerivAt_const p y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).fderiv
  exact h.symm

theorem part_diffX_off (hS : IsCompact S) (hG : Sm G)
    (h : ∀ p ∈ P, ∀ x ∉ S, part G p x = 0) :
    ∀ p ∈ P, ∀ x ∉ S, part (diffX G) p x = 0 := by
  intro p hp x hx
  have he : part G p =ᶠ[𝓝 x] 0 :=
    by filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy; exact h p hp y hy
  rw [part_diffX hG,he.fderiv_eq]
  simp

variable [CompleteSpace F]
omit [CompleteSpace F] in
theorem zeroth (hP : IsCompact P) (hS : IsCompact S) (hG : Sm G)
    (h : ∀ p ∈ P, ∀ x ∉ S, part G p x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ P, ∀ ξ, ‖𝓕 (part G p) ξ‖ ≤ C := by
  obtain ⟨B,hB⟩ := (hP.prod hS).exists_bound_of_continuousOn hG.continuous.continuousOn
  refine ⟨max 1 (volume.real S * B),by positivity,fun p hp ξ ↦ ?_⟩
  have hI : Integrable (part G p) := (part_reg hG p).continuous.integrable_of_hasCompactSupport (part_support hS h hp)
  refine (Real.norm_fourier_le_integral_norm _ _).trans ((le_trans ?_ (le_max_right _ _)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (fun x hx ↦ by rw [h p hp x hx,norm_zero]),← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on hI.norm.integrableOn (integrableOn_const hS.measure_lt_top.ne)
    hS.measurableSet (fun x hx ↦ hB (p,x) ⟨hp,hx⟩)

theorem decay_pow (hP : IsCompact P) (hS : IsCompact S)
    (k : ℕ) (hG : Sm G) (h : ∀ p ∈ P, ∀ x ∉ S, part G p x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ P, ∀ ξ, (1+‖ξ‖)^k * ‖𝓕 (part G p) ξ‖ ≤ C := by
  induction k generalizing F with
  | zero => simpa using zeroth hP hS hG h
  | succ k ih =>
    have hd := part_diffX_off hS hG h
    obtain ⟨A,hA,ha⟩ := ih hG h
    obtain ⟨B,hB,hb⟩ := ih (diffX_reg hG) hd
    refine ⟨A+B,by positivity,fun p hp ξ ↦ ?_⟩
    have hm := part_reg hG p
    have hs := part_support hS h hp
    have hi : Integrable (part G p) := hm.continuous.integrable_of_hasCompactSupport hs
    have hi' : Integrable (fderiv ℝ (part G p)) := (hm.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hs.fderiv ℝ)
    have hh := hb p hp ξ
    rw [part_diffX hG,Real.fourier_fderiv hi (hm.differentiable (by simp)) hi',
      VectorFourier.norm_fourierSMulRight,neg_apply,norm_neg,
      innerSL_apply_norm] at hh
    rw [pow_succ,mul_add,mul_one,add_mul]
    refine add_le_add (ha p hp ξ) (le_trans ?_ hh)
    rw [mul_assoc]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

theorem uniform_decay (hP : IsCompact P) (hS : IsCompact S)
    (hG : Sm G) (h : ∀ p ∈ P, ∀ x ∉ S, part G p x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ P, ∀ ξ, ‖𝓕 (part G p) ξ‖ ≤ C*weight ξ := by
  obtain ⟨C,hC,hc⟩ := decay_pow hP hS (d+1) hG h
  refine ⟨C,hC,fun p hp ξ ↦ ?_⟩
  rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact hc p hp ξ

end Aperture

end RobustWave
