module

public import Solution.TransportProfile

/-! Truncated series with an exact top-order defect. Near the central ray every correction vanishes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

open Aperture
variable {F G : Profile d} {x : Domain d}

def bump {E : Type} [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def clip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] : E → ℝ := (bump (E := E))

theorem clip_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] : Sm (clip (E := E)) := (bump (E := E)).contDiff

theorem bump_in {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {y : E} (h : ‖y‖ ≤ 1/2) : clip y = 1 :=
  (bump (E := E)).one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact h)

theorem bump_out {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {y : E} (h : 1 ≤ ‖y‖) : clip y = 0 :=
  (bump (E := E)).zero_of_le_dist (by rw [dist_zero_right]; exact h)

def seed (d : ℕ) : Profile d := fun x ↦ (clip x.2.2 : ℂ)
def term (d k : ℕ) : Profile d := next^[k] (seed d)
def series (d k : ℕ) (l : ℝ) : Profile d :=
  ∑ j ∈ Finset.range (k+1), fun x ↦ (l:ℂ)^j * term d j x

theorem term_zero (d : ℕ) : term d 0 = seed d := rfl
theorem term_succ (d k : ℕ) : term d (k+1) = next (term d k) :=
  Function.iterate_succ_apply' _ _ _

theorem term_reg (d k : ℕ) : Sm (term d k) := by
  induction k with
  | zero =>
    exact Complex.ofRealCLM.contDiff.comp
      (clip_reg.comp (contDiff_snd.comp contDiff_snd))
  | succ k ih => rw [term_succ]; exact next_reg ih

theorem series_zero (d : ℕ) (l : ℝ) : series d 0 l = seed d := by
  ext x : 1
  simp [series,term_zero]

theorem series_succ (d k : ℕ) (l : ℝ) : series d (k+1) l =
    series d k l + fun x ↦ (l:ℂ)^(k+1) * term d (k+1) x :=
  Finset.sum_range_succ _ _

theorem series_reg (d k : ℕ) (l : ℝ) : Sm (series d k l) := by
  induction k with
  | zero => rw [series_zero]; exact term_reg d 0
  | succ k ih => rw [series_succ]; exact ih.add (contDiff_const.mul (term_reg ..))

theorem series_plateau (k : ℕ) (l : ℝ) (x : Domain d) {U : Set (Vec d)} (ho : IsOpen U)
    {a : ℝ} (ha : ∀ y ∈ U, clip y = a) (hx : x.2.2 ∈ U) : series d k l x = a := by
  have hm (y : Domain d) (hy : y.2.2 ∈ U) : ∀ᶠ z : Domain d in 𝓝 y, z.2.2 ∈ U :=
    ((continuous_snd.comp continuous_snd).tendsto y).eventually (ho.eventually_mem hy)
  have ht (j : ℕ) : ∀ y : Domain d, y.2.2 ∈ U → term d (j+1) y = 0 := by
    induction j with
    | zero =>
      intro y hy
      rw [term_succ]
      apply next_local (a := a)
      intro w hw
      filter_upwards [hm w (hw ▸ hy)] with z hz
      simp [term_zero,seed,ha _ hz]
    | succ j ih =>
      intro y hy
      rw [term_succ]
      exact next_local (a := 0) fun w hw ↦ (hm w (hw ▸ hy)).mono fun z hz ↦ ih z hz
  induction k with
  | zero => simp [series_zero,seed,ha _ hx]
  | succ k ih => rw [series_succ]; simp [ih,ht k x hx]

theorem series_in (k : ℕ) (l : ℝ) (hx : ‖x.2.2‖ < 1/2) : series d k l x = 1 := by
  simpa using series_plateau k l x (U := {y | ‖y‖ < 1/2})
    (isOpen_lt continuous_norm continuous_const) (a := 1) (fun _ h ↦ bump_in (le_of_lt h)) hx

theorem series_out (k : ℕ) (l : ℝ) (hx : 1 < ‖x.2.2‖) : series d k l x = 0 := by
  simpa using series_plateau k l x (U := {y | 1 < ‖y‖})
    (isOpen_lt continuous_const continuous_norm) (a := 0) (fun _ h ↦ bump_out (le_of_lt h)) hx

end Packet

end RobustWave
