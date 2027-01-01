module

public import Solution.TraceSamples

/-! Finite coordinate expansions of differential operators with their top symbols recorded separately. -/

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


abbrev Op (d : ℕ) := (Site d → ℝ) → (Site d → ℝ)
abbrev Mark (d : ℕ) := Site d → (Site d →L[ℝ] ℝ) → ℝ

def highest (w : List (Field d)) : Mark d :=
  fun z l ↦ (w.map (fun u ↦ l (u z))).prod

inductive Expansion (m : ℕ) : Op d → Mark d → Prop
  | top {c : Site d → ℝ} (hc : Sm c) {w : List (Site d)} (hw : w.length = m) :
      Expansion m (fun f ↦ c * word w f) (fun z l ↦ c z * (w.map l).prod)
  | low {c : Site d → ℝ} (hc : Sm c) {w : List (Site d)} (hw : w.length < m) :
      Expansion m (fun f ↦ c * word w f) 0
  | plus {F G : Op d} {P Q : Mark d} (hf : Expansion m F P) (hg : Expansion m G Q) :
      Expansion m (F+G) (P+Q)
  | change {F G : Op d} {P Q : Mark d} (hf : Expansion m F P)
      (he : ∀ f, Sm f → F f = G f) (hp : ∀ z l, P z l = Q z l) : Expansion m G Q

theorem smooth_word (hf : Sm f) (w : List (Site d)) : Sm (word w f) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact δ_reg ih a

namespace Expansion
variable {F G : Op d} {P Q : Mark d}

theorem smooth (h : Expansion m F P) (hf : Sm f) : Sm (F f) := by
  induction h with
  | top hc _ => exact hc.mul (smooth_word hf _)
  | low hc _ => exact hc.mul (smooth_word hf _)
  | plus _ _ h₁ h₂ => exact h₁.add h₂
  | change _ he _ ih => rw [←he _ hf]; exact ih

theorem zero (m : ℕ) : Expansion m (0 : Op d) 0 := by
  have hc : Sm (0 : Site d → ℝ) := contDiff_const
  cases m with
  | zero =>
    apply (top hc (w:=[]) rfl).change <;> intros <;> simp
  | succ m =>
    apply (low hc (w:=[]) (by simp : ([] : List (Site d)).length < m+1)).change <;> intros <;> simp

theorem sum {J : Type*} {s : Finset J} {F : J → Op d} {P : J → Mark d}
    (h : ∀ i ∈ s, Expansion m (F i) (P i)) :
    Expansion m (∑ i ∈ s, F i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (d:=d) m)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact plus (h i (Finset.mem_insert_self ..)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Expansion

end Rays.Measurement

end RobustWave
