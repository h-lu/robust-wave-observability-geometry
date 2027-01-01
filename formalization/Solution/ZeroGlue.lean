module

public import Solution.OuterRepair
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Smooth extension by zero under first-order decay of every directional derivative. The boundary needs no regularity beyond continuity of its defining function. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f g h : E → ℝ} {x : E}

def word (w : List E) (f : E → ℝ) : E → ℝ := w.foldr δ f
theorem word_nil (f : E → ℝ) : word [] f = f := rfl
theorem word_cons (a : E) (w : List E) (f : E → ℝ) :
    word (a::w) f = δ a (word w f) := rfl

theorem word_reg (hf : ContDiffAt ℝ ∞ f x) (w : List E) :
    ContDiffAt ℝ ∞ (word w f) x := by
  induction w with
  | nil => exact hf
  | cons a w ih =>
    exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=a))

theorem word_congr (he : f =ᶠ[𝓝 x] g) (w : List E) :
    word w f =ᶠ[𝓝 x] word w g := by
  induction w with
  | nil => exact he
  | cons a w ih => exact (ih.fderiv (𝕜:=ℝ)).mono fun _ h ↦ DFunLike.congr_fun h a

def byZero (h f : E → ℝ) (x : E) := if 0 < h x then f x else 0
omit [NormedSpace ℝ E] in
theorem zero_inside (hc : Continuous h) (hx : 0 < h x) (f : E → ℝ) :
    byZero h f =ᶠ[𝓝 x] f := (continuousAt_const.eventually_lt hc.continuousAt hx).mono
      fun _ hy ↦ ite_eq_left hy

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem zero_else (hx : h x ≤ 0) (f : E → ℝ) :
    byZero h f x = 0 := ite_eq_right (not_lt.mpr hx)

structure Glues (U : Set E) (h f : E → ℝ) : Prop where
  region : IsOpen U
  cont : Continuous h
  inside : ∀ x ∈ U, 0 < h x → ContDiffAt ℝ ∞ f x
  side : ∀ x ∈ U, h x ≤ 0 → ∀ v : Ultrafilter E, ↑v ≤ 𝓝 x → (∀ᶠ y in v, 0 < h y) →
    ∀ w : List E, Tendsto (fun y ↦ ‖y-x‖⁻¹ * ‖word w f y‖) v (𝓝 0)

namespace Glues
variable (a : Glues U h f)
include a
theorem flat (hx : x ∈ U) (he : h x ≤ 0) (w : List E) :
    HasFDerivAt (byZero h (word w f)) (0 : E →L[ℝ] ℝ) x := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [zero_else he,zero_apply,sub_zero]
  apply tendsto_def.mpr
  intro s hs
  apply all_ultra
  intro v hv
  rcases v.em (fun y ↦ 0 < h y) with hu|hu
  · filter_upwards [hu,(a.side x hx he v hv hu w).eventually hs] with y hy hh
    change ‖y-x‖⁻¹ * ‖byZero h (word w f) y‖ ∈ s
    rw [byZero,ite_eq_left hy]
    exact hh
  · filter_upwards [hu] with y hy
    change ‖y-x‖⁻¹ * ‖byZero h (word w f) y‖ ∈ s
    simpa [byZero,hy] using mem_of_mem_nhds hs

theorem direction (hx : x ∈ U) (w : List E) (v : E) :
    δ v (byZero h (word w f)) x = byZero h (word (v::w) f) x := by
  rcases lt_or_ge 0 (h x) with hi|hi
  · rw [(zero_inside a.cont hi _).eq_of_nhds,δ,(zero_inside a.cont hi _).fderiv_eq]
    rfl
  · rw [zero_else hi,δ,(a.flat hx hi w).fderiv]; rfl

theorem words (hx : x ∈ U) (w : List E) :
    word w (byZero h f) x = byZero h (word w f) x := by
  induction w generalizing x with
  | nil => rfl
  | cons v w ih =>
    have he : word w (byZero h f) =ᶠ[𝓝 x] byZero h (word w f) :=
      (a.region.eventually_mem hx).mono fun _ hy ↦ ih hy
    rw [word_cons,δ,he.fderiv_eq]
    exact a.direction hx w v

theorem smooth [FiniteDimensional ℝ E] : ContDiffOn ℝ ∞ (byZero h f) U := by
  have hd (w : List E) : DifferentiableOn ℝ (byZero h (word w f)) U := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_or_ge 0 (h x) with hi|hi
    · exact ((word_reg (a.inside x hx hi) w).differentiableAt (by simp)).congr_of_eventuallyEq
        (zero_inside a.cont hi _)
    · exact (a.flat hx hi w).differentiableAt
  suffices hh : ∀ n : ℕ, ∀ w : List E, ContDiffOn ℝ n (byZero h (word w f)) U from
    contDiffOn_infty.mpr fun n ↦ hh n []
  intro n
  induction n with
  | zero => exact fun w ↦ contDiffOn_zero.mpr (hd w).continuousOn
  | succ n ih =>
    intro w
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen a.region,contDiffOn_clm_apply]
    exact ⟨hd w,by simp,fun v ↦ (ih (v::w)).congr fun _ hx ↦ a.direction hx w v⟩
end Glues

end Packet

end RobustWave
