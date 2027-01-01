module

public import Solution.EdgeDecay

/-! All directional derivatives, after division by the distance to an arbitrary side point, have limit zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {Ω : Set (Vec d)} {Q : Batch P} {u : Coeff P}
  {v : Ultrafilter (Flat d)} {z : Flat d}

open StarFront

theorem words_jets {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
    {f : ι → Flat d → ℝ} {e : ℤ} {c : Bool} (hf : Jets T e c f) (w : List (Flat d)) :
    Jets T e c (fun i ↦ word w (f i)) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact ih.next a

namespace Edge
variable (h : Edge P z v) (hΩ : SmoothDomain Ω) (hu : Q.Chosen Ω u)
include h
theorem release {f : Flat d → ℝ} (hf : Grade (h.weight Q) 1 false f) :
    Rapid (h.scale Q) f := by
  refine ((h.decay Q).mul hf.poly).congr ?_
  change ∀ᶠ y in v, Q.H y * normalized (h.weight Q) 1 f y = f y
  filter_upwards [h.inner] with y hy
  simp [normalized,weight]
  exact mul_div_cancel₀ _ (Q.H_pos hy).ne'

theorem scaled {f : Flat d → ℝ} (hf : Rapid (h.scale Q) f) :
    Tendsto (fun y ↦ ‖y-z‖⁻¹ * ‖f y‖) v (𝓝 0) :=
  ((h.distance Q).mul_rapid (hf.mono (g:=fun y ↦ ‖f y‖) (by simp))).limit

include hΩ hu
theorem data :
    Data (flat Ω) (h.route Q) (fun _ ↦ Q.trial u) (fun _ ↦ Q.H) (fun _ ↦ Q.bg) :=
  (h.sweep Q).data (j:=number P) hΩ (h.inner.mono fun _ hi ↦ rank_band hi)
    (Eventually.of_forall fun _ ↦ hu) EventuallyEq.rfl

theorem wave (w : List (Flat d)) :
    Tendsto (fun y ↦ ‖y-z‖⁻¹ * ‖word w (Q.fixedWave Ω u) y‖) v (𝓝 0) := by
  have hd := h.data hΩ hu
  exact h.scaled (Q:=Q) (h.release (Q:=Q) (words_jets (hd.change.restore hd.field) w).value)

theorem shift (w : List (Flat d)) :
    Tendsto (fun y ↦ ‖y-z‖⁻¹ * ‖word w (Q.changeV Ω u) y‖) v (𝓝 0) :=
  h.scaled (Q:=Q) (words_jets (h.data hΩ hu).shift w).value.rap

end Edge

end Packet

end RobustWave
