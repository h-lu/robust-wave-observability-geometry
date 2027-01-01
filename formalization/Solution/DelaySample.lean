module

public import Solution.DelayEquation
public import Solution.MeasuredLinear

/-! Time translation commutes with every entry of the stationary measurement frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Measurement
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {a₁ b₁ u₁ : ℝ × X → ℝ} {t l N : ℝ} {m : ℕ} {L : Directions (d+1) m}
  {F : Measurement.Frame (d+1) m} {ρ : Vec (d+1) → ℝ}


open Waves (Slot)
omit [MeasurableSpace X] [IsManifold Iₘ ∞ X]
theorem Static.translate (h : Static F L) (f : Site (d+1) → ℝ) (s : ℝ) (i : Slot m) :
    Measurement.diff (F.vec i) (fun z ↦ f (z-(s,0))) =
      fun z ↦ Measurement.diff (F.vec i) f (z-(s,0)) := by
  ext1 z
  have he : F.vec i z = F.vec i (z-(s,0)) := by
    cases i <;> simp [h.time,h.space]
  rw [Measurement.diff,Measurement.diff,δ,δ,fderiv_comp_sub,he]

theorem Static.delayed_sample (h : Static F L) (a₁ : ℝ × X → ℝ)
    (p : X) (y : V) (l b s t : ℝ) :
    F.sample l b (localField p (delayed s a₁)) (t,y) =
      F.sample l b (localField p a₁) (t-s,y) := by
  have he : localField (d:=d+1) p (delayed s a₁) =
      fun z ↦ localField p a₁ (z-(s,0)) := by ext1; simp [localField,delayed]
  rw [he]
  apply jet_ext <;> simp only [Frame.value,Frame.grad,Frame.bend,h.translate,Prod.mk_sub_mk,sub_zero]
  all_goals intros; trivial

theorem cutSpace_eq {s : ℝ} (ha : a =ᶠ[𝓝 q] 1) (hq : q ∈ (cₚ).source) (t : ℝ) :
    localField (d:=d+1) p (cutSpace a a₁ s) =ᶠ[𝓝 (t,(cₚ) q)] localField p (delayed s a₁) := by
  have he : Tendsto (cₚ).symm (𝓝 ((cₚ) q)) (𝓝 q) := by
    simpa only [(cₚ).left_inv hq] using ((cₚ).symm.continuousAt ((cₚ).map_source hq)).tendsto
  filter_upwards [(he.comp continuousAt_snd.tendsto).eventually ha] with z hz
  change a ((cₚ).symm z.2) = 1 at hz
  simp only [localField,cutSpace,Pi.mul_apply,fixed,hz,one_mul]

theorem Static.cut_sample (h : Static F L) (ha : a =ᶠ[𝓝 q] 1)
    (hq : q ∈ (cₚ).source) (a₁ : ℝ × X → ℝ) (l b s t : ℝ) :
    F.sample l b (localField p (cutSpace a a₁ s)) (t,(cₚ) q) =
      F.sample l b (localField p a₁) (t-s,(cₚ) q) := by
  rw [F.congr (cutSpace_eq ha hq t),h.delayed_sample]

end Recovery

end RobustWave
