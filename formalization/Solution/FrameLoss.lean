module

public import Solution.FrameForm

/-! A rapidly vanishing first triple and a one-sided estimate on the last generator preclude successful selection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Measurement

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer Select Lorentz.Repair
open Waves (Slot)
variable {n d : ℕ} {u v w : Site d → Site d} {f g a b : Site d → ℝ} {x y z : Site d}
  {l h r s : ℝ} {i j : Slot n}
local notation "slot" => Lorentz.Repair.entry
namespace Frame
variable (A : Frame d n)

variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {e : ℤ} {c : Bool} {F : Family ι (Vec d)} {L H : ι → ℝ}


def observation (A : Frame d n) (F : Family ι (Vec d)) (T : Track d (Vec d) W)
    (L : ι → ℝ) (k : ι) := A.sample (L k) (W.val k)⁻¹ (F k) (T.atPt k)

structure Loss (T : Track d (Vec d) W) (F : Family ι (Vec d)) : Prop where
  value : Grade W 1 true (T.get F)
  quad : Grade W 2 true (T.get fun k ↦ A.square (F k))
  mixed : Grade W 3 true (T.get fun k ↦ A.mix (F k) (A.square (F k)))
  oneSided : ∃ b, Grade W 4 true b ∧ ∀ᶠ k in R.l, A.square (A.square (F k)) (T.atPt k) ≤ b k

variable {A}

theorem observation_bound (A : Frame d n) (hf : Jets T 1 false F)
    (hl : Poly R L) : Poly R (fun k ↦ ‖A.observation F T L k‖) := by
  have hw : UnitAt W 1 W.val := T.weigh (H:=fun k _ ↦ W.val k) EventuallyEq.rfl
  have hu := A.grades hf (Jets.parameter T (Grade.plain hl W))
    (Jets.parameter T (Grade.inv hw))
  have he : (-1:ℤ)+1=0 := by norm_num
  simpa only [he,normalized_zero] using! hu.value.poly

theorem Loss.reject (h : A.Loss T F) (ht : Packet.Thin R) (hf : Jets T 1 false F)
    (hl : Poly R L) (hu : UnitAt W 0 (fun k ↦ (reading (A.observation F T L k)).size)) :
    False := by
  have hr : ∀ᶠ k in R.l, ∀ᶠ y in 𝓝 (T.atPt k), SmAt (F k) y := by
    filter_upwards [hf.reg] with k hk
    exact hk.eventually_nhds.mono fun _ hy ↦ Packet.flat_local hy
  apply reading_survives ht (A.observation_bound hf hl) hu
  · apply (h.value.fast rfl).congr
    filter_upwards with k
    change F k (T.atPt k) / (W.val k ^ (1:ℤ)) = (W.val k)⁻¹ * F k (T.atPt k)
    rw [zpow_one,div_eq_inv_mul]
  · apply ((h.quad.fast rfl).mul (hl.pow 2)).congr
    filter_upwards with k
    rw [observation,A.Q_eq]
    simp [normalized,Track.get,div_eq_mul_inv]; ring
  · apply ((h.mixed.fast rfl).mul (hl.pow 4)).congr
    filter_upwards [hr] with k hk
    rw [observation,A.S_eq hk]
    simp [normalized,Track.get,div_eq_mul_inv]; ring
  obtain ⟨b,hb,he⟩ := h.oneSided
  refine ⟨_,(hb.fast rfl).mul (hl.pow 6),?_⟩
  filter_upwards [hr,he] with k hk hh
  rw [observation,A.Z_eq hk]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (W.val k)⁻¹^4 * L k^6)).trans_eq
  simp [normalized,div_eq_mul_inv]; ring

end Frame

end Rays.Measurement

end RobustWave
