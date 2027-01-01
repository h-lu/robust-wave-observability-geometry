module

public import Solution.KitEstimate
public import Solution.UniformCost
public import Solution.ReadingSite

/-! Rapid displacements are preserved by smooth chart maps and by families with polynomial first derivatives on rapid displacements. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Real Lorentz.Repair Packet
variable {ι : Type*} {R : Scale ι} {W : Weight R} {H D L M N : ι → ℝ} {c : Bool} {e : ℤ}
  {μ a b k l x y : ℝ} {n j m : ℕ}
open Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : ι → E} {p : E} {g : E → F} {H₁ : ι → E → F}


theorem when_all {I : Type*} {P Q : ι → I → Prop} (ht : Thin R)
    (h : ∀ u : ι → I, (∀ᶠ i in R.l, P i (u i)) → ∀ᶠ i in R.l, Q i (u i)) :
    ∀ᶠ i in R.l, ∀ x, P i x → Q i x := by
  apply across ht
  intro u
  rcases ht.split (fun i ↦ P i (u i)) with hu|hu
  · exact (h u hu).mono fun _ hi _ ↦ hi
  exact hu.mono fun _ hi hh ↦ (hi hh).elim

def CloseBy (R : Scale ι) (u v : ι → E) := Rapid R (fun i ↦ dist (u i) (v i))

namespace CloseBy
variable (h : CloseBy R u v)
omit [NormedSpace ℝ E] in
theorem refl (R : Scale ι) (u : ι → E) : CloseBy R u u :=
  (Rapid.zero R).congr (Eventually.of_forall fun _ ↦ (dist_self _).symm)

include h

omit [NormedSpace ℝ E] in
theorem symm : CloseBy R v u := Rapid.congr h (Eventually.of_forall fun _ ↦ dist_comm ..)

omit [NormedSpace ℝ E] in
theorem tendsto (hv : Tendsto v R.l (𝓝 p)) : Tendsto u R.l (𝓝 p) :=
  tendsto_of_tendsto_of_dist hv (Rapid.limit h.symm)

theorem map (hv : Tendsto v R.l (𝓝 p)) (hg : ContDiffAt ℝ ∞ g p) :
    CloseBy R (g ∘ u) (g ∘ v) := by
  obtain ⟨K,S,hs,hK⟩ := (hg.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).exists_lipschitzOnWith
  apply ((Poly.const R (K:ℝ)).mul_rapid h).mono
  filter_upwards [hv.eventually hs,(h.tendsto hv).eventually hs] with i hi hi'
  rw [abs_of_nonneg dist_nonneg]
  exact (hK.dist_le_mul _ hi' _ hi).trans (le_abs_self _)

theorem family (ht : Thin R)
    (hf : ∀ z : ι → E, CloseBy R z v → (∀ᶠ i in R.l, DifferentiableAt ℝ (H₁ i) (z i)) ∧
      Poly R (fun i ↦ ‖fderiv ℝ (H₁ i) (z i)‖)) :
    CloseBy R (fun i ↦ H₁ i (u i)) (fun i ↦ H₁ i (v i)) := by
  let D := fun i ↦ closedBall (v i) (dist (u i) (v i))
  have hc (z : ι → E) (hz : ∀ᶠ i in R.l, z i ∈ D i) : CloseBy R z v := by
    apply Rapid.mono h
    filter_upwards [hz] with i hi
    rw [abs_of_nonneg dist_nonneg,abs_of_nonneg dist_nonneg]
    exact hi
  have hd : ∀ᶠ i in R.l, ∀ x ∈ D i, DifferentiableAt ℝ (H₁ i) x :=
    when_all ht fun z hz ↦ (hf z (hc z hz)).1
  obtain ⟨b,hb,he⟩ := ht.uniform_le (D:=D) (f:=fun i x ↦ ‖fderiv ℝ (H₁ i) x‖)
    fun z hz ↦ (hf z (hc z hz)).2
  apply (hb.mul_rapid h).mono
  filter_upwards [hd,he] with i hi hh
  rw [abs_of_nonneg dist_nonneg,Pi.mul_apply,dist_eq_norm,dist_eq_norm]
  apply le_trans _ (le_abs_self _)
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le hi hh
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)

end CloseBy

end Rays

end RobustWave
