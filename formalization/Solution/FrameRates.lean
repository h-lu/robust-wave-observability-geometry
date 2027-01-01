module

public import Solution.FrameObservations
public import Solution.ChannelRates

/-! Bounds for moving-frame samples and their spatial and temporal derivatives in arbitrary compact tests. -/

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

variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {e : ℤ} {c : Bool} {F : Family ι (Vec d)} {L H : ι → ℝ}


variable {P Q : Family ι (Vec d)} {j₀ : ℤ}
    {Y : ι → Site d → Select.Jet n}

structure Sampled (T : Track d (Vec d) W) (e : ℤ) (Y : ι → Site d → Select.Jet n) : Prop where
  reg : ∀ᶠ k in R.l, SmAt (Y k) (T.atPt k)
  entry : ∀ i, Jets T e false (fun k ↦ probe i ∘ Y k)

theorem Frame.grades (A : Frame d n) (hf : Jets T e false F) (hp : Jets T 0 false P)
    (hq : Jets T j₀ false Q) :
    Sampled T (j₀+e) (fun k x ↦ A.sample (P k x) (Q k x) (F k) x) := by
  refine ⟨?_,A.probe_jets hf hp hq⟩
  filter_upwards [hf.reg,hp.reg,hq.reg] with k hi hl hh
  exact A.sample_at (Packet.flat_local hi) (Packet.flat_local hl) (Packet.flat_local hh)

theorem Sampled.value (hY : Sampled T e Y) :
    Grade W e false (fun k ↦ ‖Y k (T.atPt k)‖) :=
  probe_norm fun i ↦ (hY.entry i).value

theorem Sampled.derivative (hY : Sampled T e Y) :
    Grade W e false (fun k ↦ ‖fderiv ℝ (Y k) (T.atPt k)‖) := by
  apply Packet.norm_op
  intro v
  apply probe_norm
  intro i
  apply ((hY.entry i).next v).value.congr
  filter_upwards [hY.reg] with k hk
  have hd := (probe i).comp_hasFDerivAt (hk.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv v

theorem Frame.poly (A : Frame d n) (hf : Jets T 0 false F)
    (hl : Poly R L) (hh : Poly R H) :
    Poly R (fun k ↦ ‖fderiv ℝ (A.sample (L k) (H k) (F k)) (T.atPt k)‖) := by
  have hu := A.grades hf (StarFront.bound_constant T (Grade.plain hl W))
    (StarFront.bound_constant T (Grade.plain hh W))
  simpa only [zero_add,normalized_zero] using hu.derivative.poly

end Rays.Measurement

end RobustWave
