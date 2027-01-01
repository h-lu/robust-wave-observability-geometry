module

public import Solution.ReadChannels

/-! Componentwise smoothness and first derivative estimates for all normalized measurements used by the selection lemma. -/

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
theorem Thin.constant (h : Thin R) {X : Type*} [Finite X] (f : ι → X) :
    ∃ x, ∀ᶠ i in R.l, f i = x := by
  by_contra hn
  push Not at hn
  have ha : ∀ᶠ i in R.l, ∀ x, f i ≠ x :=
    eventually_all.mpr fun x ↦ (h.split (fun i ↦ f i = x)).resolve_left
      (by simpa using hn x)
  have := h.live
  obtain ⟨i,hi⟩ := ha.exists
  exact hi _ rfl

theorem flat_local {f : Flat d → ℝ} {x : Flat d} (hf : Local (d:=d) f x) :
    ContDiffAt ℝ ∞ f x := by
  simpa +instances only [←modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
    using hf.reg

theorem entry_jets {f : ι → Flat d → ℝ} {e : ℤ} (hf : Jets T e c f) (k : Option (Coord d)) :
    Jets T e c (fun i ↦ entry k (f i)) := by
  rcases k with _|v
  · exact hf
  · exact hf.next (direction v)

theorem channel_jets {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω) {f H : ι → Flat d → ℝ}
    (hf : Jets T 1 false f) (hh : Jets T 1 false H) (hw : T.get H =ᶠ[R.l] W.val) (k : Channel d) :
    Jets T 0 false (fun i ↦ channel Ω k (f i) (H i)) := by
  have hu := T.weigh hw
  unfold channel
  by_cases h : k.1 = true
  · simp only [h,ite_true]
    exact ((entry_jets (hf.quad hΩ.admissible) k.2).div (hh.pow 2) (hu.pow 2)).cast (by norm_num)
  · simp only [ite_eq_right h]
    exact ((entry_jets hf k.2).div hh hu).cast (by norm_num)

def Measured (Ω : Set (Vec d)) (A : Batch P) (x : Flat d) (u : Coeff P) (k : Channel d)
    (L : ℝ) :=
  let f := channel Ω k (A.trial u) A.H
  DifferentiableAt ℝ f x ∧ |f x| ≤ L ∧ ‖fderiv ℝ f x‖ ≤ L

theorem Measured.relax {Ω : Set (Vec d)} {A : Batch P} {x : Flat d} {u : Coeff P} {k : Channel d}
    {L M : ℝ} (h : Measured Ω A x u k L) (he : L ≤ M) : Measured Ω A x u k M :=
  ⟨h.1,h.2.1.trans he,h.2.2.trans he⟩

namespace Test
variable (h : Test T Q)
include h
variable (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include hw

variable {u : ι → Coeff P} (hu : ∀ᶠ i in R.l, u i ∈ cube (Index P))
include hu

theorem measured {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω) (k : ι → Channel d) :
    Affordable R (fun i ↦ Measured Ω (Q i) (T.atPt i) (u i) (k i)) := by
  obtain ⟨a,ha⟩ := h.thin.constant k
  have hj := channel_jets hΩ (h.trial hw hu) (h.weight hw) hw a
  have hv := hj.value.poly
  have hd := (der_bound hj).poly
  rw [normalized_zero] at hv hd
  refine ⟨_,poly_max (poly_abs hv) hd,?_⟩
  filter_upwards [ha,hj.reg] with i hi hr
  rw [hi]
  exact ⟨(flat_local hr).differentiableAt (by simp),le_max_left ..,le_max_right ..⟩
end Test

end Packet

end RobustWave
