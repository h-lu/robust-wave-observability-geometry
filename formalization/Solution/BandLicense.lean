module

public import Solution.BandZone

/-! One threshold per band, valid simultaneously for all points and coefficients. The controlled subset satisfies every hypothesis of the selection lemma. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront Module
namespace Batch
variable (Q : Batch P)

def domain (J K : ℝ) := {x | P.band J x ∧ Control K (Q.readAt x)}

structure License (Ω : Set (Vec d)) (J K : ℝ) : Prop where
  high : 10 ≤ K
  size : P.M ≤ K
  span : J/P.τ ≤ K
  clear : ∀ x, P.band J x → Q.Clear x K
  measure : ∀ x, zone P J x → ∀ u ∈ cube (Index P), ∀ k, Measured Ω Q x u k (K/(d+1:ℝ))

namespace License
variable {Q} {K L : ℝ} {Ω : Set (Vec d)} (h : Q.License Ω J K)
include h

theorem relax (hle : K ≤ L) : Q.License Ω J L where
  high := h.high.trans hle
  size := h.size.trans hle
  span := h.span.trans hle
  clear x hx := (h.clear _ hx).relax hle
  measure x hx u hu k := (h.measure _ hx u hu k).relax (by gcongr)

theorem bounds (u : Coeff P) (hu : u ∈ cube (Index P)) (x : Flat d) (hx : P.band J x) :
    ‖(Q.readAt x u).row‖ ≤ K ∧ ‖(Q.readAt x u).q‖ ≤ K := by
  have hk : 0 ≤ K := by linarith [h.high]
  have he (k : Channel d) : |readChan (Q.readAt x u) k| ≤ K/(d+1:ℝ) := by
    rw [Q.read_eq hx.1.2 Ω]
    exact (h.measure _ (band_in hx) u hu k).2.1
  simpa only [mul_div_cancel₀ _ (by positivity : (d+1:ℝ) ≠ 0)] using chan_bound (by positivity) he

theorem lip (u : Coeff P) (hu : u ∈ cube (Index P)) (hx : P.band J x) (hy : P.band J y)
    (he : dist x y ≤ 1/K) :
    ‖(Q.readAt x u).row - (Q.readAt y u).row‖ ≤ K*dist x y ∧
    |(Q.readAt x u).Q - (Q.readAt y u).Q| ≤ K*dist x y ∧
    ‖(Q.readAt x u).q - (Q.readAt y u).q‖ ≤ K*dist x y := by
  have hk : 0 ≤ K := by linarith [h.high]
  have ht (k : Channel d) : |readChan (Q.readAt x u) k - readChan (Q.readAt y u) k|
      ≤ K/(d+1:ℝ)*dist x y := by
    rw [Q.read_eq hx.1.2 Ω,Q.read_eq hy.1.2 Ω,←Real.norm_eq_abs,dist_eq_norm]
    have hs := segment_zone hx hy h.span he
    exact (convex_segment (𝕜:=ℝ) x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (h.measure _ (hs hz) u hu k).1)
      (fun z hz ↦ (h.measure _ (hs hz) u hu k).2.2) (right_mem_segment ..) (left_mem_segment ..)
  have heq : (d+1:ℝ)*(K/(d+1:ℝ)*dist x y) = K*dist x y := by field_simp
  simpa only [heq] using chan_sub (by positivity) ht

theorem site : Site K (Q.domain J K) Q.readAt where
  high := h.high
  ball _ hx := mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.1.1.norm.trans h.size)
  rich _ hx := hx.2
  bounds u hu x hx := h.bounds u hu x hx.1
  lip u hu _ hx _ hy := h.lip u hu hx.1 hy.1

end License

end Batch

end Packet

end RobustWave
