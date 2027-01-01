module

public import Solution.SourceTransform

/-! Cauchy–Schwarz in time for each orientation, using the common majorant and the spatial flux formula. -/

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
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}
open Beam
namespace Cut
variable (C : Cut Ω K b) {p : Vec d}


theorem time_bound {F : ℝ → ℝ} {G : ℝ → ℂ} (ht : t ∈ J b) (hF : IntegrableOn F (J b))
    (hm : Measurable F) (hp : ∀ s, 0 ≤ F s) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ s ∈ J b, ‖G s‖^2 ≤ A * F s) :
    ‖∫ s in Icc t b, G s‖^2 ≤ A * volume.real (J b) * ∫ s in J b, F s := by
  have hs : Icc t b ⊆ J b := Icc_subset_Icc ht.1 le_rfl
  have hi : IntegrableOn (fun _ ↦ (1:ℝ)) (Icc t b) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hq : (fun s ↦ 1 * Real.sqrt (F s)^2) = F :=
    funext fun s ↦ by rw [one_mul,Real.sq_sqrt (hp s)]
  have hh := weight_pair hi hm.sqrt (Eventually.of_forall (fun _ ↦ zero_le_one))
    (by rw [hq]; exact hF.mono_set hs) (Real.sqrt_nonneg A)
    (h := G) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
      rw [mul_one,← Real.sqrt_mul ha]
      exact Real.le_sqrt_of_sq_le (h s (hs hs')))
  rw [hq,Real.sq_sqrt ha,setIntegral_const,smul_eq_mul,mul_one] at hh
  refine hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (measureReal_mono hs isCompact_Icc.measure_lt_top.ne) ha)
    (setIntegral_mono_set hF (Eventually.of_forall hp) (Eventually.of_forall fun _ hx ↦ hs hx))
    (integral_nonneg hp) (mul_nonneg ha measureReal_nonneg))

def energy (u : ℝ × Vec d → ℂ) (ξ : Vec d) :=
  total (C.forcing u) b ξ + total (C.outside u) b ξ

theorem energy_nn (u : ℝ × Vec d → ℂ) (ξ : Vec d) : 0 ≤ C.energy u ξ :=
  add_nonneg (total_nn _ _ _) (total_nn _ _ _)

theorem spectrum_budget (hu : Sm u) :
    Integrable (C.energy u) ∧
    (∫ ξ, C.energy u ξ) = budget d * (mass (C.forcing u) b + mass (C.outside u) b) ∧
    ∀ᵐ ξ, IntegrableOn (fun s ↦ C.target u s ξ) (J b) ∧
      (∫ s in J b, C.target u s ξ) = C.energy u ξ := by
  obtain ⟨hf,h₁,hs⟩ := (C.forcing_strip hu).budget_time b
  obtain ⟨hg,h₂,ht⟩ := (C.outside_strip hu).budget_time b
  refine ⟨hf.add hg,?_,?_⟩
  · unfold energy
    rw [integral_add hf hg,h₁,h₂,mul_add]
  filter_upwards [hs,ht] with ξ hs' ht'
  exact ⟨hs'.add ht',integral_add hs' ht'⟩

theorem target_meas (hu : Sm u) (ξ : Vec d) : Measurable (fun s ↦ C.target u s ξ) :=
  by
    change Measurable (fun s : ℝ ↦ Strip.profile (C.forcing u) (ξ,s) + Strip.profile (C.outside u) (ξ,s))
    have h : Measurable (fun s : ℝ ↦ (ξ,s)) := measurable_const.prodMk measurable_id
    exact (((C.forcing_strip hu).profile_meas.measurable.comp h).add
      ((C.outside_strip hu).profile_meas.measurable.comp h))

def Directional (A : ℝ) := 0 ≤ A ∧ ∀ u : ℝ × Vec d → ℂ, Sm u → ∀ t ∈ C.early,
    ∀ᵐ ξ, ∀ e ρ, aligned e ξ ρ →
    ‖C.amp (D (1,0) u) t ξ - (ρ : ℂ)*Complex.I*C.amp u t ξ‖^2 ≤
      A * (1+ρ^2) * C.energy u ξ

theorem directional : ∃ A, C.Directional A := by
  obtain ⟨A,hA,h⟩ := C.source_bound
  refine ⟨A * volume.real (J b),mul_nonneg hA measureReal_nonneg,?_⟩
  intro u hu t ht
  filter_upwards [(C.spectrum_budget hu).2.2] with ξ hξ
  intro e ρ ha
  obtain ⟨p,hp,hm⟩ := C.max_point e
  have hh := time_bound (G := fun s ↦ ∫ x, source (C.test e p ρ) u (s,x))
    (C.early_sub ht) hξ.1 (C.target_meas hu ξ) (fun s ↦ C.target_nn u s ξ)
    (show 0 ≤ A * (1+ρ^2) by positivity) (fun s hs ↦ by
      rw [C.source_integral ha p hu,norm_mul,phase_norm,one_mul]
      exact h u hu (s,e,p) ⟨hs,by simpa [Metric.mem_sphere] using ha.1,hp⟩ ξ ρ)
  rw [C.source_initial hu ht ha hp hm,norm_mul,phase_norm,one_mul,hξ.2] at hh
  linarith

end Cut

end Aperture

end RobustWave
