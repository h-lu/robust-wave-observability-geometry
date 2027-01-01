module

public import Solution.AssembledList
public import Solution.WordCriterion

/-! Converting operator norms into all the ordered derivative tests of a local field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Lorentz.Repair Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track d (Vec d) W}
   {F G : Family ι (Vec d)} {c : Bool}


theorem norm_words (hf : ∀ᶠ i in R₁.l, SmAt (F i) (Z.atPt i))
    (hh : ∀ k : ℕ, Grade W 0 c (fun i ↦ ‖iteratedFDeriv ℝ k (F i) (Z.atPt i)‖))
    (w : List (Site d)) (k : ℕ) :
    Grade W 0 c (fun i ↦ ‖iteratedFDeriv ℝ k (word w (F i)) (Z.atPt i)‖) := by
  induction w generalizing k with
  | nil => exact hh _
  | cons a w ih =>
    apply grade_factor (ih (k+1)) (Poly.const R₁ ‖a‖)
    filter_upwards [hf] with i hi
    rw [abs_of_nonneg (norm_nonneg _),←norm_iteratedFDeriv_fderiv,word_cons]
    exact norm_iteratedFDeriv_clm_apply_const
      ((word_reg hi w).fderiv_right (m:=∞) (by simp)) (by simp)

theorem norm_reading (hs : Z.smooth F) (hf : ∀ᶠ i in R₁.l, SmAt (F i) (Z.atPt i))
    (hh : ∀ k : ℕ, Grade W 0 c (fun i ↦ ‖iteratedFDeriv ℝ k (F i) (Z.atPt i)‖)) :
    Jets Z 0 c F := by
  apply Waves.word_criterion hs
  intro w
  apply grade_mono (norm_words hf hh w 0)
  exact Eventually.of_forall fun _ ↦ by simp [norm_iteratedFDeriv_zero]

theorem zero_plain {f : ι → ℝ} (h : Grade W 0 c f) : Poly R₁ f := by
  simpa only [normalized_zero] using h.poly

end Recovery

end RobustWave
