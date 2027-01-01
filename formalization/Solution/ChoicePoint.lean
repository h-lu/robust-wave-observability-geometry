module

public import Solution.MotionRates

/-! Pointwise alternative with polynomial cost. Either one can drive the coefficient map or every realization is already safe. -/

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
namespace Batch
variable {z : Flat d} {K L : ℝ} {A : Batch P}

def Clear (A : Batch P) (z : Flat d) (K : ℝ) :=
  Good K (A.readAt z) ∨ ∀ u ∈ cube (Index P), 1 ≤ K*(A.readAt z u).size

theorem size_nonneg (r : Reading d) : 0 ≤ r.size := by
  unfold Reading.size
  positivity

theorem Clear.relax (h : A.Clear z K) (hle : K ≤ L) : A.Clear z L := by
  rcases h with h|h
  · exact Or.inl (h.relax hle)
  exact Or.inr fun u hu ↦ (h u hu).trans (mul_le_mul_of_nonneg_right hle (size_nonneg _))
end Batch

namespace Test
variable (h : Test T Q)
include h
variable (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include hw

theorem safe_poly {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω)
    (hv : Grade W 1 true (fun i ↦ (Q i).side (T.atPt i)))
    {u : ι → Coeff P} (hu : ∀ᶠ i in R.l, u i ∈ cube (Index P)) :
    Affordable R (fun i K ↦ 1 ≤ K*((Q i).readAt (T.atPt i) (u i)).size) := by
  obtain ⟨hn,hp⟩ := h.safe hw hv hu hΩ
  rw [normalized_zero] at hp
  refine ⟨_,hp,?_⟩
  filter_upwards [h.active,hn] with i hi he
  rw [(Q i).size_at hi.2 _ Ω,Pi.inv_apply]
  exact (inv_mul_cancel₀ he).ge

theorem safe_clear {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω)
    (hv : Grade W 1 true (fun i ↦ (Q i).side (T.atPt i))) :
    Affordable R (fun i ↦ (Q i).Clear (T.atPt i)) := by
  have ha : Affordable R (fun i K ↦ ∀ u ∈ cube (Index P),
      1 ≤ K*((Q i).readAt (T.atPt i) u).size) :=
    h.thin.uniform (fun i x s t ht hs ↦ hs.trans
      (mul_le_mul_of_nonneg_right ht (Batch.size_nonneg _))) fun _ hu ↦ h.safe_poly hw hΩ hv hu
  exact ha.mono (Eventually.of_forall fun _ _ h ↦ Or.inr h)

theorem clear {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω) :
    Affordable R (fun i ↦ (Q i).Clear (T.atPt i)) := by
  rcases h.thin.split (fun i ↦ P.r/100 ≤ ‖(T.atPt i).2-P.p‖) with he|he
  · by_cases hv : Poly R (fun i ↦ (Q i).H (T.atPt i) / (Q i).side (T.atPt i))
    · obtain ⟨S,hS⟩ := h.thin.pick ((h.active.and he).mono fun i hi ↦ (Q i).local_hit hi.1 hi.2)
      exact (h.good hw hS hv).mono (Eventually.of_forall fun _ _ hg ↦ Or.inl hg)
    · apply h.safe_clear hw hΩ
      apply Grade.quick
      apply h.thin.inverse
      · filter_upwards [W.pos] with i hi
        simp [normalized,(Q i).side_pos (T.atPt i) |>.ne',hi.ne']
      intro hl
      apply hv
      apply hl.congr
      filter_upwards [hw] with i hi
      change (Q i).H (T.atPt i) = _ at hi
      simp [normalized,hi]
  · exact h.safe_clear hw hΩ (h.side_small hw (he.mono fun _ hi ↦ le_of_not_ge hi))
end Test

end Packet

end RobustWave
