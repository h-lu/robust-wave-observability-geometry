module

public import Solution.ThinScale

/-! Derivative estimates for cutoff profiles on arbitrary affine translates. Compact support gives a global bound for each derivative separately. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool}

open StarFront
theorem clip_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E] (T : Track d (Vec d) W)
    {φ : ι → Flat d → E} {A : ι → Flat d →L[ℝ] E}
    (ha : ∀ i, Sm (φ i)) (hd : ∀ i z, HasFDerivAt (φ i) (A i) z)
    (hb : ∀ u, Poly R (fun i ↦ ‖A i u‖)) :
    Jets T 0 false (fun i ↦ Packet.clip ∘ φ i) := by
  let f := Complex.ofRealCLM ∘ Packet.clip (E:=E)
  have hs : Sm f := Complex.ofRealCLM.contDiff.comp clip_reg
  have hc : HasCompactSupport f := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf (n : ℕ) : Poly R (fun i ↦ ‖iteratedFDeriv ℝ n f (φ i (T.atPt i))‖) := by
    obtain ⟨M,hM⟩ := (hc.iteratedFDeriv n).exists_bound_of_continuous
      (hs.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    exact Poly.bdd (C:=M) <| Eventually.of_forall fun i ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hM _
  exact (poly_pull T (Eventually.of_forall fun _ ↦ hs) (Eventually.of_forall ha) hd hb hf).re

theorem clip_scales {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E] (T : Track d (Vec d) W)
    (A : Flat d →L[ℝ] E) (b : ι → E) {k : ι → ℝ} (hk : Poly R k) :
    Jets T 0 false (fun i z ↦ Packet.clip (k i • (A z - b i))) := by
  apply clip_jets (φ:=fun i z ↦ k i • (A z - b i)) T
    (fun i ↦ (contDiff_const (c:=k i)).smul (A.contDiff.sub contDiff_const))
    (fun i z ↦ (A.hasFDerivAt.sub_const (b i)).const_smul (k i))
  intro u
  exact (hk.mul (Poly.const R ‖A u‖)).mono (by simp [norm_smul])

theorem clock_jets (T : Track d (Vec d) W) (hJ : Poly R (fun i ↦ (S i).J)) :
    Jets T 0 false (fun i ↦ (S i).cut) := by
  apply clip_scales T (ContinuousLinearMap.fst ℝ ℝ (Vec d)) (fun i ↦ (S i).c.1)
    (k:=fun i ↦ (S i).span⁻¹)
  exact (hJ.mul (Poly.const R P.τ⁻¹)).congr (Eventually.of_forall fun i ↦ by simp [Station.span,div_eq_mul_inv])

theorem cover_jets (T : Track d (Vec d) W) (hk : Poly R (fun i ↦ (S i).K (Q i)))
    (ha : Grade W 1 c (fun i ↦ (Q i).side (S i).c)) :
    Jets T 1 c (fun i ↦ (S i).cover (Q i)) := by
  have hw : Jets T 1 c (fun i _ ↦ (Q i).side (S i).c) := bound_constant T ha
  have hc := hw.mul (clip_scales T (ContinuousLinearMap.id ℝ (Flat d)) (fun i ↦ (S i).c) hk)
  simpa only [add_zero,Bool.or_false] using! hc

end Packet

end RobustWave
