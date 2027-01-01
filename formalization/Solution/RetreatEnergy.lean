module

public import Solution.FluxCone

/-! Monotonicity on nested exterior regions by Green's identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WaveSpeed

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
  [MeasurableSpace X] {B : Body d X} [IsManifold 𝓘(ℝ,Vec d) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Lorentz
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec d)
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Fine" => ContMDiff Iₛ Iᵣ ∞
variable {a g : ℝ × X → ℝ} {χ : X → ℝ} {s t L : ℝ}


theorem dissipation (hB : Admissible B) (ha : Fine a) (hg : Fine g)
    (he : ∀ z : ℝ × X, z.2 ∈ B.D → Lorentz.box B a z = a z)
    (hz : ∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0)
    (hc : ∀ z : ℝ × X, z.2 ∈ B.D →
      dt g z * density B a z ≤ 2 * dt a z * dot B g a z) :
    Antitone (energy B g a) := by
  apply antitone_of_deriv_nonpos (fun t ↦ (energy_deriv hB ha hg t).differentiableAt)
  intro t
  rw [(energy_deriv hB ha hg t).deriv]
  let u := (fun x ↦ g (t,x)) * fun x ↦ dt a (t,x)
  let v := fun x ↦ a (t,x)
  have hu : ContMDiff Iₘ Iᵣ ∞ u := (space_reg hg t).mul (space_reg (dt_reg ha) t)
  have hv : ContMDiff Iₘ Iᵣ ∞ v := space_reg ha t
  calc
    _ ≤ ∫ x, 2 * greenTerm B u v x ∂B.vol := by
      refine integral_mono_ae
        (hB.vol_int ((rate_cont hB ha hg).comp (continuous_const.prodMk continuous_id)).continuousOn)
        (hB.vol_int (continuous_const.mul (hB.greenTerm_cont hu hv)).continuousOn) ?_
      filter_upwards [hB.volumeFacts.ae_mem] with x hx
      exact rate_le B ha hg (t,x) (he _ hx) (hc _ hx)
    _ = 0 := by
      rw [integral_const_mul,hB.green hu hv]
      have ht : (∫ x, u x * normalD B v x ∂B.area) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hB.area_ae] with x hx
        have hw : dt a (t,x) = 0 := by
          unfold dt
          rw [show (fun s ↦ a (s,(t,x).2)) = fun _ ↦ (0:ℝ) from funext fun s ↦ hz s x hx]
          exact (hasDerivAt_const _ _).deriv
        simp [u,hw]
      rw [ht,mul_zero]

theorem energy_le (hB : Admissible B) (ha : Fine a)
    (he : ∀ z : ℝ × X, z.2 ∈ B.D → Lorentz.box B a z = a z)
    (hz : ∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0)
    (hχ : ContMDiff Iₘ Iᵣ ∞ χ) (hL : 0 < L)
    (hc : ∀ x ∈ B.D, gradDot B χ χ x ≤ L^2) (ht : 0 ≤ t) :
    (∫ x, cutoff χ L (t,x) * a (t,x)^2 ∂B.vol) ≤ energy B (cutoff χ L) a 0 := by
  have hg := cutoff_reg hχ L
  refine le_trans ?_ (dissipation hB ha hg he hz
    (fun z hx ↦ flux_le _ hχ hL a z (hc z.2 hx)) ht)
  have hd : Continuous (density B a) :=
    ((ha.continuous.pow 2).add ((dt_reg ha).continuous.pow 2)).add (dot_reg hB ha ha).continuous
  refine integral_mono
    (hB.vol_int ((hg.continuous.mul (ha.continuous.pow 2)).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
    (hB.vol_int ((hg.continuous.mul hd).comp (continuous_const.prodMk continuous_id)).continuousOn)
    fun x ↦ ?_
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (gradDot_self_nonneg _ _ _))) (smoothTransition.nonneg _)

end WaveSpeed

end RobustWave
