module

public import Solution.VariableDirections

/-! Laws for iterated moving-frame derivatives and their reconstruction in a fixed basis. -/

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


def Regular (w : List (Field d)) := ∀ u ∈ w, Sm u

variable {l₁ l₂ : List (Field d)}

theorem regular_cons : Regular (u::l₁) ↔ Sm u ∧ Regular l₁ := by
  simp [Regular]

theorem act_reg (hw : Regular l₁) (hf : Sm f) : Sm (act l₁ f) := by
  induction l₁ with
  | nil => exact hf
  | cons u w ih => exact diff_reg (regular_cons.mp hw).1 (ih (regular_cons.mp hw).2)

theorem act_congr (w : List (Field d)) (he : f =ᶠ[𝓝 z] g) : act w f =ᶠ[𝓝 z] act w g := by
  induction w with
  | nil => exact he
  | cons u _ ih => exact diff_congr u ih

theorem act_add (hw : Regular l₁) (hf : Sm f) (hg : Sm g) :
    act l₁ (f+g) = act l₁ f + act l₁ g := by
  induction l₁ with
  | nil => rfl
  | cons u w ih =>
    have hh := (regular_cons.mp hw).2
    rw [act_head,ih hh,diff_add _ (act_reg hh hf) (act_reg hh hg)]; rfl

theorem act_sub (hw : Regular l₁) (hf : Sm f) (hg : Sm g) :
    act l₁ (f-g) = act l₁ f - act l₁ g := by
  induction l₁ with
  | nil => rfl
  | cons u w ih =>
    have hh := (regular_cons.mp hw).2
    rw [act_head,ih hh,diff_sub _ (act_reg hh hf) (act_reg hh hg)]; rfl

theorem act_scale (hw : Regular l₁) (hf : Sm f) (c : ℝ) :
    act l₁ (c • f) = c • act l₁ f := by
  induction l₁ with
  | nil => rfl
  | cons u w ih =>
    have hh := (regular_cons.mp hw).2
    rw [act_head,ih hh,diff_scale _ (act_reg hh hf)]; rfl

theorem act_sum {I : Type*} (hw : Regular l₁) {A : Finset I} {F : I → Site d → ℝ}
    (h : ∀ i ∈ A, Sm (F i)) : act l₁ (∑ i ∈ A, F i) = ∑ i ∈ A, act l₁ (F i) := by
  classical
  induction l₁ with
  | nil => rfl
  | cons u w ih =>
    have hh := (regular_cons.mp hw).2
    rw [act_head,ih hh,diff_sum _ (fun i hi ↦ act_reg hh (h i hi))]; rfl

theorem slot_bound (a : Site n) (i : Slot n) : |slot i a| ≤ ‖a‖ := by
  cases i with
  | none => simpa only [Real.norm_eq_abs] using! norm_fst_le a
  | some i =>
    simpa only [Real.norm_eq_abs] using! (PiLp.norm_apply_le a.2 i).trans (norm_snd_le a)

theorem slot_basis (i j : Slot n) :
    slot i (basisST j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [Lorentz.Repair.entry,basisST,axis,PiLp.single_apply,eq_comm]

theorem basis_pair (a : Site n) (i : Slot n) : pairing a (basisST i) = slot i a := by
  cases i
  · exact pairing_tm _
  exact pairing_sp _ _

end Rays.Measurement

end RobustWave
