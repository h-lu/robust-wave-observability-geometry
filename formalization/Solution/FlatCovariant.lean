module

public import Solution.HiddenFlat

/-! Exact chart reduction of the frozen covariant tensor and its norm. All tensor slots and both levels of contraction are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

variable {Ω : Set (Vec d)} {p : Vec d} {x : Flat d} {f : Flat d → ℝ}

theorem word_of_zero (w : List (Flat d)) : word w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons v w ih => rw [word_cons,ih]; exact δ_const 0 v

theorem word_zero_dir (f : Flat d → ℝ) (w : List (Flat d)) (h : 0 ∈ w) : word w f = 0 := by
  induction w with
  | nil => simp at h
  | cons v w ih =>
    rcases List.mem_cons.mp h with he|he
    · rw [word_cons,←he,δ_zero]
    · rw [word_cons,ih he]; exact δ_const 0 v

theorem flat_cov (Ω : Set (Vec d)) (p : Vec d) (f : Flat d → ℝ)
    (r : ℕ) (x : Flat d) (v : Fin r → Flat d) :
    RobustWave.cov (flat Ω) p f r x v = word (List.ofFn v) f x := by
  classical
  induction r generalizing x with
  | zero => rw [RobustWave.cov,List.ofFn_zero]; rfl
  | succ r ih =>
    let w : Fin r → Flat d := fun i ↦ v i.succ
    have hz (i : Fin r) : word (List.ofFn (Function.update w i 0)) f = 0 :=
      word_zero_dir _ _ (List.mem_ofFn.mpr ⟨i,Function.update_self ..⟩)
    rw [RobustWave.cov,List.ofFn_succ,word_cons]
    simp only [ih,flat_gamma,show ((0:ℝ),(0:Vec d)) = 0 from rfl]
    change _ - (∑ i, word (List.ofFn (Function.update w i 0)) f x) = _
    simp only [hz,Pi.zero_apply,Finset.sum_const_zero,sub_zero]
    rfl

theorem flat_inverse (Ω : Set (Vec d)) (p y : Vec d) (i j : Option (Fin d)) :
    inverseST (flat Ω) p y i j = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [inverseST,Matrix.one_apply]

abbrev Tuple (d r : ℕ) := Fin r → Option (Fin d)
def tensorValue {r : ℕ} (f : Flat d → ℝ) (a : Tuple d r) :=
  word (List.ofFn (basisST ∘ a)) f

theorem flat_size (Ω : Set (Vec d)) (f : Flat d → ℝ) (r : ℕ) (x : Flat d) :
    jetSize (flat Ω) f r x.1 x.2 = sqrt (∑ a : Tuple d r, (tensorValue f a x)^2) := by
  classical
  have h (a : Tuple d r) :
      (∑ e : Tuple d r, tensorValue f a x * tensorValue f e x *
        ∏ i, (if a i = e i then (1:ℝ) else 0)) = (tensorValue f a x)^2 := by
    rw [Finset.sum_eq_single a]
    · simp [pow_two]
    · intro b _ hb
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hb)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero]
    · simp
  simp only [jetSize,flat_cov,flat_inverse]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ ↦ h a)

end Packet

end RobustWave
