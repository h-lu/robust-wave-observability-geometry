module

public import Solution.FrameGrades

/-! The moving-frame sample is a smooth jet-valued function. Every scalar entry respects the weight calculus. -/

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


theorem first_at (hf : SmAt f z) : SmAt (A.first f) z := by
  unfold first pack
  apply ContDiffAt.sum
  intro i _
  have hh : SmAt (diff (A.vec i) f) z :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply (A.smooth i).contDiffAt
  exact hh.smul (contDiffAt_const (c:=basisST i))

theorem second_at (hf : SmAt f z) : SmAt (A.second f) z := by
  unfold second assemble
  apply ContDiffAt.sum
  intro i _
  have hh : SmAt (diff (A.vec i) f) z :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply (A.smooth i).contDiffAt
  exact ((ContinuousLinearMap.smulRightL ℝ (Site n) (Site n) (slot i)).contDiff.contDiffAt).comp
    z (A.first_at hh)

theorem sample_at (hf : SmAt f z) (ha : SmAt a z) (hb : SmAt b z) :
    SmAt (fun x ↦ A.sample (a x) (b x) f x) z :=
  ((hb.mul hf).prodMk ((hb.mul ha).smul (A.first_at hf))).prodMk
    ((hb.mul (ha.pow 2)).smul (A.second_at hf))

variable {P Q : Family ι (Vec d)} {j₀ : ℤ}

theorem probe_jets (hf : Jets T e false F) (hp : Jets T 0 false P)
    (hq : Jets T j₀ false Q) (i : Key n) :
    Jets T (j₀+e) false (fun k x ↦ probe i (A.sample (P k x) (Q k x) (F k) x)) := by
  rcases i with _|i
  · exact hq.mul hf
  rcases i with i|⟨i,j⟩
  · apply (((hq.mul hp).mul (jets_diff (A.smooth i) hf)).cast (by simp)).congr
    filter_upwards with k
    filter_upwards with x
    exact (A.grad ..).symm
  apply (((hq.mul (hp.pow 2)).mul (jets_diff (A.smooth j)
    (jets_diff (A.smooth i) hf))).cast (by simp)).congr
  filter_upwards with k
  filter_upwards with x
  exact (A.bend ..).symm

end Frame

end Rays.Measurement

end RobustWave
