module

public import Solution.Strip

/-! Uniform absorption at the origin of frequency space by a small-volume estimate, without any quantitative unique continuation premise. -/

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

theorem Slice.trivial_bound (hf : Slice f) (hS : IsCompact S) (hh : ∀ x ∉ S, f x = 0)
    (ξ : Vec d) : ‖𝓕 f ξ‖^2 ≤ volume.real S * ∫ x, ‖f x‖^2 := by
  rw [osc_fourier,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (f := fun x ↦ osc ξ x * f x) (fun x hx ↦ by simp [hh x hx]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (f := fun x ↦ ‖f x‖^2) (fun x hx ↦ by simp [hh x hx])]
  have hi : IntegrableOn (fun _ ↦ (1:ℝ)) S := integrableOn_const hS.measure_lt_top.ne
  have he := weight_pair hi hf.reg.continuous.measurable.norm
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (by simpa [IntegrableOn] using (hf.square.integrableOn (s := S))) zero_le_one
    (h := fun x ↦ osc ξ x * f x)
    (Eventually.of_forall fun x ↦ by simp [osc_norm])
  simpa [setIntegral_const] using he

def smallRadius (S : Set (Vec d)) (r : ℝ) :=
  0 < r ∧ volume.real (Metric.ball (0 : Vec d) r) * volume.real S ≤ 1/2

theorem exists_radius [Nontrivial (Vec d)] (S : Set (Vec d)) : ∃ r, smallRadius S r := by
  let L := volume.real S
  have hL : 0 ≤ L := measureReal_nonneg
  let a := 1 / (2 * (L+1))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨U,hU,ho,hv⟩ := ({(0 : Vec d)} : Set _).exists_isOpen_lt_of_lt
    (μ := volume) (ENNReal.ofReal a) (by rw [measure_singleton]; exact ENNReal.ofReal_pos.mpr ha)
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho 0 (hU (mem_singleton 0))
  have hr'' := ENNReal.toReal_mono (ENNReal.ofReal_ne_top)
    ((measure_mono hr').trans hv.le)
  rw [ENNReal.toReal_ofReal ha.le] at hr''
  refine ⟨r,hr,(mul_le_mul_of_nonneg_right hr'' hL).trans ?_⟩
  change 1 / (2 * (L+1)) * L ≤ 1/2
  field_simp
  linarith

theorem Slice.absorb {r : ℝ} (hf : Slice f) (hS : IsCompact S) (hr : smallRadius S r)
    (hh : ∀ x ∉ S, f x = 0) {F : Vec d → ℝ} (hF : Integrable F)
    (hp : ∀ ξ, 0 ≤ F ξ) (he : ∀ᵐ ξ, r ≤ ‖ξ‖ → ‖𝓕 f ξ‖^2 ≤ F ξ) :
    (∫ x, ‖f x‖^2) ≤ 2 * ∫ ξ, F ξ := by
  let P := Metric.ball (0 : Vec d) r
  let L := ∫ x, ‖f x‖^2
  have hL : 0 ≤ L := integral_nonneg fun _ ↦ sq_nonneg _
  have hm : MeasurableSet P := measurableSet_ball
  have h₁ : (∫ ξ in P, ‖𝓕 f ξ‖^2) ≤ 1/2 * L := by
    refine le_trans (b := ∫ _ξ in P, volume.real S * L)
      (integral_mono hf.transform_sq.integrableOn
        (integrableOn_const measure_ball_lt_top.ne) (hf.trivial_bound hS hh)) ?_
    rw [setIntegral_const,smul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr.2 hL
  have h₂ : (∫ ξ in Pᶜ, ‖𝓕 f ξ‖^2) ≤ ∫ ξ, F ξ := by
    refine (integral_mono_ae hf.transform_sq.integrableOn hF.integrableOn ?_).trans
      (setIntegral_le_integral hF (Eventually.of_forall hp))
    filter_upwards [ae_restrict_mem hm.compl,ae_restrict_of_ae he] with ξ hξ he'
    apply he'
    simpa [P,Metric.mem_ball] using hξ
  have h₃ := (integral_add_compl hm hf.transform_sq).trans hf.plancherel
  change _ = L at h₃
  change L ≤ _
  linarith


end Aperture

end RobustWave
