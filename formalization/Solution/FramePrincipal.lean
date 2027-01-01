module

public import Solution.FrameExpansion

/-! Passing from coordinate derivatives to any smooth moving directions preserves the product principal symbol. -/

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
open Packet (word word_cons word_nil)
variable {m : ℕ} {w₀ : List (Site d)} {w₁ : List (Field d)}


namespace Expansion
variable {F G : Op d} {P Q : Mark d}

theorem product (hu : Sm u) (ha : Sm a) (hw : w₀.length ≤ m) :
    Expansion (m+1) (fun f ↦ diff u (a * word w₀ f))
      (fun z l ↦ if w₀.length = m then l (u z) * (a z * (w₀.map l).prod) else 0) := by
  let c := fun i ↦ a * (slot i ∘ u)
  let F := fun (i : Slot d) (f : Site d → ℝ) ↦ c i * word (basisST i::w₀) f
  let P := fun (i : Slot d) (z : Site d) (l : Site d →L[ℝ] ℝ) ↦
    if w₀.length = m then c i z * l (basisST i) * (w₀.map l).prod else 0
  have hc (i) : Sm (c i) := ha.mul ((slot i).contDiff.comp hu)
  have h₁ (i) (_ : i ∈ Finset.univ) : Expansion (m+1) (F i) (P i) := by
    rcases hw.eq_or_lt with he|he
    · apply (top (hc i) (w:=basisST i::w₀) (by simp [he] : _ = m+1)).change
      · exact fun _ _ ↦ rfl
      intro z l
      simp [P,he,mul_assoc]
    apply (low (hc i) (w:=basisST i::w₀) (by simp [he] : _ < m+1)).change
    · exact fun _ _ ↦ rfl
    intro z l
    simp [P,he.ne]
  have h₂ := low (diff_reg hu ha) (w:=w₀) (Nat.lt_succ_of_le hw)
  apply ((sum h₁).plus h₂).change
  · intro f hf
    simp only [Pi.add_apply,Finset.sum_apply,F,word_cons,c,
      diff_mul u ha (smooth_word hf _)]
    rw [diff_eq u (word w₀ f),Finset.mul_sum,mul_comm (word w₀ f)]
    simp only [mul_assoc]
  intro z l
  simp only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply,add_zero,P,c,Pi.mul_apply,
    Function.comp_apply]
  split
  next he =>
    conv_rhs => rw [←components (u z),map_sum]
    simp only [map_smul,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  next _ => simp

theorem step (hu : Sm u) (h : Expansion m F P) :
    Expansion (m+1) (fun f ↦ diff u (F f)) (fun z l ↦ l (u z) * P z l) := by
  induction h with
  | top hc hw =>
    apply (product hu hc hw.le).change (fun _ _ ↦ rfl)
    intro z l
    simp [hw]
  | low hc hw =>
    apply (product hu hc hw.le).change (fun _ _ ↦ rfl)
    intro z l
    simp [hw.ne]
  | plus ha hb ih₁ ih₂ =>
    apply (ih₁.plus ih₂).change
    · exact fun f hf ↦ (diff_add _ (ha.smooth hf) (hb.smooth hf)).symm
    intro z l; simp [mul_add]
  | change _ he hp ih =>
    apply ih.change
    · intro f hf; rw [he _ hf]
    intro z l; rw [hp]

theorem actions (hw : Regular w₁) :
    Expansion w₁.length (act w₁) (highest w₁) := by
  induction w₁ with
  | nil =>
    apply (top (c:=1) (d:=d) (w:=[]) contDiff_const rfl).change
    · intro f hf; simp [act_nil,word_nil]
    intro z l; simp [highest]
  | cons u w ih =>
    rw [regular_cons] at hw
    exact (ih hw.2).step hw.1

end Expansion

end Rays.Measurement

end RobustWave
