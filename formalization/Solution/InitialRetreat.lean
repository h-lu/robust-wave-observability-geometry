module

public import Solution.RetreatEnergy

/-! Localized initial energy of a smooth orbit bounded by its distance from the prescribed displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes.Swing

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
variable {D} {f : ℝ → Lp (Vec n) 2 B.vol} (h : D.Swing f) (Y : Atlas B)


open WaveSpeed Lorentz
variable {χ : X → ℝ} {L t : ℝ}

theorem initial_retreat (i : Fin n) (u : Core hB n) (hχ : ContMDiff Iₘ Iᵣ ∞ χ)
    (hu : ∀ x ∈ B.D, 0 < χ x → u.rep =ᶠ[𝓝 x] 0) (L : ℝ) :
    energy B (cutoff χ L) (h.field Y i) 0 ≤ ‖h.slice Y 0 - u‖^2 := by
  let a := h.field Y i
  let w := h.slice Y 0 - u
  have ha := h.spacetime Y i
  have hd : Continuous (WaveSpeed.density B a) :=
    ((ha.continuous.pow 2).add ((dt_reg ha).continuous.pow 2)).add (dot_reg hB ha ha).continuous
  rw [Core.norm_eq,← Piece.jet_integral hB w.test]
  refine integral_mono_ae
    (hB.vol_int (((cutoff_reg hχ L).continuous.mul hd).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
    (hB.vol_int (Piece.jet_cont hB w.test).continuousOn) ?_
  filter_upwards [hB.volumeFacts.ae_mem] with x hx
  change smoothTransition (χ x - L*0) * WaveSpeed.density B (h.field Y i) (0,x) ≤ Piece.jetSq B w.rep x
  rw [mul_zero,sub_zero]
  by_cases hn : 0 < χ x
  · have he : (fun y ↦ h.field Y i (0,y)) =ᶠ[𝓝 x] compReal i w.rep := by
      filter_upwards [hu x hx hn] with y hy
      simp [w,hy,field]
    have hg : dot B (h.field Y i) (h.field Y i) (0,x) ≤ gradSize B w.rep x ^ 2 := by
      unfold dot
      rw [gradDot_congr_left B he,gradDot_symm,gradDot_congr_left B he]
      exact grad_component_sq_le B w.test.1 i x
    have hv : h.field Y i (0,x)^2 ≤ ‖w.rep x‖^2 := by
      rw [show h.field Y i (0,x) = compReal i w.rep x from he.eq_of_nhds,compReal_apply,
        ← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) _
    refine (mul_le_of_le_one_left ?_ (smoothTransition.le_one _)).trans ?_
    · exact add_nonneg (by positivity) (gradDot_self_nonneg _ _ _)
    rw [WaveSpeed.density,h.still,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact add_le_add hv hg
  rw [smoothTransition.zero_of_nonpos (not_lt.mp hn),zero_mul]
  unfold Piece.jetSq
  positivity

theorem retreat (i : Fin n) (u : Core hB n) (hχ : ContMDiff Iₘ Iᵣ ∞ χ)
    (hu : ∀ x ∈ B.D, 0 < χ x → u.rep =ᶠ[𝓝 x] 0) (hL : 0 < L)
    (hc : ∀ x ∈ B.D, gradDot B χ χ x ≤ L^2) (ht : 0 ≤ t) :
    (∫ x, cutoff χ L (t,x) * (h.field Y i (t,x))^2 ∂B.vol) ≤ ‖h.slice Y 0 - u‖^2 :=
  (energy_le hB (h.spacetime Y i) (fun _ ↦ h.equation Y i)
    (fun _ _ hx ↦ h.wall Y i hx _) hχ hL hc ht).trans (h.initial_retreat Y i u hχ hu L)

end Modes.Swing

end RobustWave
