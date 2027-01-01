module

public import Solution.BandTests

/-! Real and imaginary components of a varying family of packets. The massive residual retains rapid decay on the inner time interval. -/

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
theorem kg_jets {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω)
    {f : ι → Flat d → ℝ} {N : ι → ℝ} {e : ℤ}
    (hN : Poly R N) (hf : Jets T e true f) :
    Jets T e true (fun i ↦ kg Ω (N i) (f i)) := by
  have h := (var_const T (hN.pow 2)).mul hf
  rw [zero_add,Bool.false_or] at h
  exact (hf.wave hΩ.admissible).sub h

theorem part_jets {F : ι → Flat d → ℂ} {e : ℤ} (hu : Thin R) (hf : CJets T e c F)
    (b : ι → Bool) : Jets T e c (fun i ↦ Station.part (b i) ∘ F i) := by
  rcases hu.split (fun i ↦ b i = true) with h|h
  · apply hf.im.congr
    filter_upwards [h] with i hi
    simp only [hi,Station.part,ite_true]
    rfl
  · apply hf.re.congr
    filter_upwards [h] with i hi
    simp only [Station.part,ite_eq_right hi]
    rfl

namespace Test
variable (h : Test T Q) {j : ι → ColumnIndex d}
  (ha : ∀ᶠ i in R.l, (S i).onRay (Q i) (j i).1 (T.atPt i))
include h

theorem regime {u : ι → ToneIndex d}
    (ha : ∀ᶠ i in R.l, (S i).onRay (Q i) (u i) (T.atPt i)) :
    Regime T (fun i ↦ (S i).K (Q i)) (fun i ↦ (Q i).N)
      (fun i ↦ (S i).wave (Q i) (u i)) (fun i ↦ (S i).c) := by
  have ht := ha.mono fun _ hi ↦ hi.tube
  have hk := h.width_poly ht
  refine ⟨h.width_high ht,hk,Eventually.of_forall fun _ ↦ Station.frequency ..,?_,
    Eventually.of_forall fun _ ↦ Station.bound ..,Eventually.of_forall fun _ ↦ phase_mass ..,
    ha.mono fun _ hi ↦ hi.place_bound⟩
  apply (((Poly.const R 2).mul (hk.pow 4)).add h.mass).mono
  exact Eventually.of_forall fun i ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact ((S i).wave_bound _ _).trans (le_abs_self _)

include ha
theorem raw : Jets T 0 false (fun i ↦ (S i).raw (Q i) (j i)) :=
  part_jets h.thin (h.regime ha).field (fun i ↦ (j i).2)

theorem raw_error (Ω : Set (Vec d)) :
    Jets T 0 true (fun i ↦ kg Ω (Q i).N ((S i).raw (Q i) (j i))) := by
  apply (part_jets h.thin (h.regime ha).residual (fun i ↦ (j i).2)).congr
  exact Eventually.of_forall fun _ ↦ EventuallyEq.of_eq (kg_proj (packet_reg ..) _ _ _).symm

end Test

end Packet

end RobustWave
