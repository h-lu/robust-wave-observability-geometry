module

public import Solution.RingTrajectory

/-! Original L² norms. A ball in the initial slice gives a polynomial lower bound, and the spacetime residual retains its exponential smallness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

open Metric
variable {Ω : Set (Vec d)} {k K ε : ℝ}

def mass (d : ℕ) (k ε : ℝ) :=
  Real.sqrt (ε^d * volume.real (ball (0 : Vec d) 1) * (k/2)^2)

def size (Ω : Set (Vec d)) (b : ℝ) :=
  l2 (slab (flat Ω).vol b) (fun _ ↦ (1 : ℝ))

theorem mass_pos (d : ℕ) (hk : 0 < k) (hε : 0 < ε) : 0 < mass d k ε := by
  have hv : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold mass
  positivity

theorem mass_est (hΩ : SmoothDomain Ω) (hT : 1 ≤ T) (hk : 0 < k) (hε : 0 < ε)
    {w : Vec d → Vec 1} (hw : Continuous w)
    (hs : ball x (ε/T) ⊆ Ω) (hl : ∀ y ∈ ball x (ε/T), k/2 ≤ ‖w y‖) :
    mass d k ε ≤ T^d * l2 (flat Ω).vol w := by
  have ht := zero_lt_one.trans_le hT
  let μ : Measure (Vec d) := volume.restrict (ball x (ε/T))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hμ : μ ≤ (flat Ω).vol := Measure.restrict_mono hs le_rfl
  have hq := hΩ.volumeFacts.memLp hw.continuousOn 2
  have hq' := hq.mono_measure hμ
  have hh : l2 μ (fun _ ↦ k/2) ≤ l2 (flat Ω).vol w := by
    apply le_trans _ (l2_mono hμ hq)
    refine ENNReal.toReal_mono hq'.eLpNorm_ne_top (eLpNorm_mono_ae
      aestronglyMeasurable_const ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < k/2)]
    exact hl y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ T^d))
  unfold mass
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by positivity) (l2_nonneg _ _),?_⟩
  rw [mul_pow,l2_sq (memLp_const (k/2)),integral_const,Real.norm_eq_abs,sq_abs,smul_eq_mul]
  have he : μ.real univ = (ε/T)^d * volume.real (ball (0 : Vec d) 1) := by
    unfold μ
    rw [Measure.real_def,Measure.restrict_apply_univ,Measure.addHaar_ball_of_pos _ _ (by positivity),
      finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [he,div_pow ε T]
  have hh' : 0 < T^d := by positivity
  field_simp
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)

theorem scalar_mem (Ω : Set (Vec d)) (b : ℝ) (hg : Measurable g) (hf : Sm f) :
    AEStronglyMeasurable (residual (flat Ω) (scalar g) (line ∘ f)) (slab (flat Ω).vol b) := by
  rw [funext (scalar_residual Ω g hf)]
  exact (line.continuous.measurable.comp
    ((hg.mul hf.continuous.measurable).sub (scalar_reg hf).continuous.measurable)).aestronglyMeasurable

theorem GeoBounds.l2_error (hg : GeoBounds d L k K)
    (H : Annulus P A B L M T D p u) (hΩ : SmoothDomain Ω) (hL : 0 < L) (hD : 0 < D)
    (i : Fin d) (a : Vec d) (b : ℝ) {C : ℝ} (hC : B+K ≤ C) :
    l2 (slab (flat Ω).vol b)
      (residual (flat Ω) (scalar (select A C (spun i a b L u))) (line ∘ spun i a b L u)) ≤
      K * (Real.exp (-(L/4*T)) * (D*T^2)) * size Ω b := by
  have := hΩ.volumeFacts.finite
  have := slab_finite (flat Ω).vol b
  have hf := H.spun_reg hL i a b
  have := hg.upper
  refine l2_dominated (scalar_mem Ω b (select_meas A C hf) hf) (memLp_const (1:ℝ))
    (by positivity) (Eventually.of_forall fun z ↦ ?_)
  rw [scalar_residual_norm _ _ hf,norm_one,mul_one]
  exact hg.total_error H hL hD i a b hC z

end Layers

end RobustWave
