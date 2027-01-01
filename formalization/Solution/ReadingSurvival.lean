module

public import Solution.ReadingTime

/-! A polynomial lower bound for a reading survives the addition of a nonnegative square to its last generator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Lorentz.Repair Packet
variable {ι : Type*} {R : Scale ι} {W : Weight R} {d : ℕ}
    {j : ι → Jet d} {F : ι → Reading d} {b : ι → ℝ}

def Upper (R : Scale ι) (a : ι → ℝ) :=
  ∃ b, Rapid R b ∧ ∀ᶠ i in R.l, a i ≤ b i

theorem upper_fast (h : Rapid R b) : Upper R b :=
  ⟨_,h,Eventually.of_forall fun _ ↦ le_rfl⟩

theorem z_small (ht : Thin R) (hj : Poly R (fun i ↦ ‖j i‖))
    (hq : Rapid R (fun i ↦ (reading (j i)).Q))
    (hs : Rapid R (fun i ↦ (reading (j i)).S))
    (hz : Upper R (fun i ↦ (reading (j i)).Z)) :
    Rapid R (fun i ↦ (reading (j i)).Z) := by
  obtain ⟨b,hb,he⟩ := hz
  let F := fun i ↦ reading (j i)
  let t := fun i ↦ (F i).p.1
  let W : Weight R := ⟨fun _ ↦ 1,Eventually.of_forall fun _ ↦ one_pos⟩
  rcases dichotomy ht W t with hu|hu
  · rw [UnitAt,normalized_zero] at hu
    have ha : Poly R t := (poly_p hj).mono (Eventually.of_forall fun i ↦ by
      rw [←Real.norm_eq_abs]; exact (norm_fst_le _).trans (le_abs_self _))
    have hh := ((((Poly.const R 2).mul (q_time hj)).mul ha).mul_rapid hs).sub
      (((q_time hj).pow 2).mul_rapid hq)
    apply sandwiched (hh.mul (hu.2.pow 2)) hb _ he
    filter_upwards [hu.1] with i hi
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.inv_apply,inv_pow,←div_eq_mul_inv]
    rw [div_le_iff₀ (sq_pos_of_ne_zero hi),mul_comm _ (t i ^ 2)]
    exact cone_inequality (F i)
  apply sandwiched (sq_decay (q_small hj (p_small hq hu))).neg hb _ he
  filter_upwards with i
  rw [Reading.Z,form_self,Pi.neg_apply]; linarith [sq_nonneg ‖(reading (j i)).q.2‖]

theorem reading_survives (ht : Thin R) (hj : Poly R (fun i ↦ ‖j i‖))
    (hu : UnitAt W 0 (fun i ↦ (reading (j i)).size))
    (hv : Rapid R (fun i ↦ (reading (j i)).v))
    (hq : Rapid R (fun i ↦ (reading (j i)).Q))
    (hs : Rapid R (fun i ↦ (reading (j i)).S))
    (hz : Upper R (fun i ↦ (reading (j i)).Z)) : False :=
  incompatible ht hu (((sq_decay hv).add (sq_decay hq)).add
    (sq_decay hs) |>.add (sq_decay (z_small ht hj hq hs hz)))

end Select

end RobustWave
