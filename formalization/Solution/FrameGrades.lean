module

public import Solution.MeasuredLinear
public import Solution.UniformCost

/-! Variable directions preserve weighted jet estimates. Finitely many continuous linear observations bound the jet norm. -/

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


theorem jets_diff (hu : Sm u) (hf : Jets T e c F) :
    Jets T e c (fun k ↦ diff u (F k)) := by
  let A (i : Slot d) (k : ι) := (slot i ∘ u) * δ (basisST i) (F k)
  have hh (i : Slot d) : Jets T e c (A i) := by
    have hv := Jets.fixed T (StarFront.Kernel.local_flat ((slot i).contDiff.comp hu) _)
    simpa only [zero_add,Bool.false_or] using! hv.mul (hf.next (basisST i))
  apply (Jets.sum (s:=Finset.univ) fun i _ ↦ hh i).congr
  filter_upwards with k
  rw [diff_eq,Finset.sum_apply]

abbrev Key (n : ℕ) := Option (Slot n ⊕ (Slot n × Slot n))

def probe : Key n → Select.Jet n →L[ℝ] ℝ
  | none => (ContinuousLinearMap.fst ℝ ℝ (Site n)).comp (ContinuousLinearMap.fst ..)
  | some (.inl i) => (slot i).comp ((ContinuousLinearMap.snd ℝ ℝ (Site n)).comp
      (ContinuousLinearMap.fst ..))
  | some (.inr (i,j)) => (slot j).comp ((ContinuousLinearMap.apply ℝ (Site n)
      (basisST i)).comp (ContinuousLinearMap.snd ..))

theorem probe_norm {Y : ι → Select.Jet n}
    (hh : ∀ i, Grade W e c (fun k ↦ probe i (Y k))) :
    Grade W e c (fun k ↦ ‖Y k‖) := by
  apply Packet.norm_pair
  · apply Packet.norm_pair
    · exact Packet.norm_real (hh none)
    exact Packet.norm_flat (hh (some (.inl none))) (fun j ↦ hh (some (.inl (some j))))
  have h (i : Slot n) : Grade W e c (fun k ↦ ‖(Y k).2 (basisST i)‖) :=
    Packet.norm_flat (hh (some (.inr (i,none)))) (fun j ↦ hh (some (.inr (i,some j))))
  apply Packet.grade_mono ((h none).add (Grade.sum (s:=Finset.univ) fun j _ ↦ h (some j)))
  filter_upwards with k
  rw [abs_of_nonneg (norm_nonneg _),Pi.add_apply,Finset.sum_apply]
  exact (Packet.op_bound _).trans (le_abs_self _)

end Rays.Measurement

end RobustWave
