module

public import Solution.TangentExpansion

/-! Correcting the first row exactly with a uniformly bounded additive map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Metric Real
open scoped NNReal
variable {d n : ℕ} {I J : Type*} {r s K L M : ℝ}
namespace Screen
variable (E : Vec n →ₗᵢ[ℝ] Vec d)


abbrev Data (n : ℕ) := Row n × Flat n

structure Approx (d : ℕ) (L : ℝ) (A : (I → ℝ) →ₗ[ℝ] Jet n) where
  move : Data n → I → ℝ
  cost : ∀ x i, |move x i| ≤ L * ‖x‖
  add : ∀ x y, move x - move y = move (x-y)
  first : ∀ x, ‖(A (move x)).1 - x.1‖ ≤ ‖x‖/104
  second : ∀ x z, ‖(A (move x)).2 z - middle d x.2 z‖ ≤ ‖x‖/104 * ‖z‖

def price (K L : ℝ) := 27*(1+K)+2*L

include E in
theorem drive {A : (I → ℝ) →ₗ[ℝ] Jet n} (D : Approx d L A)
    (hd : 2 ≤ d) (hl : 0 ≤ L) (hK : 0 ≤ K) {P : (I → ℝ) → Jet n}
    (hp : Continuous P) (hb : ∀ u ∈ cube I, ‖P u‖ ≤ K)
    (ha : ∀ u v, P u - P v = A (u-v)) :
    Nonempty (Drive (price K L) (fun u ↦ reading (P u))) := by
  let F := fun x : Data n ↦ ((A (D.move x)).1,x.2)
  have hh (x y : Data n) : F x - F y = F (x-y) := by
    simp only [F,Prod.mk_sub_mk,Prod.snd_sub,←D.add,map_sub,Prod.fst_sub]
  have he (x : Data n) : ‖F x-x‖ ≤ ‖x‖/2 := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    change max ‖(A (D.move x)).1 - x.1‖ ‖x.2-x.2‖ ≤ _
    rw [sub_self,norm_zero]
    exact max_le (by linarith only [D.first x,norm_nonneg x]) (by positivity)
  obtain ⟨g,hg,hc,hm⟩ := invert_shift F hh he
  refine ⟨⟨hp.fst,reading_cont.comp hp,fun x y ↦ D.move (g (x,y)),?_,?_,?_,?_⟩⟩
  · intro x y i
    have hh := (D.cost _ i).trans (mul_le_mul_of_nonneg_left (hc (x,y)) hl)
    rw [Prod.norm_def] at hh
    unfold price
    linarith only [hh,mul_nonneg (show 0 ≤ 27*(1+K) by positivity)
      (show 0 ≤ max ‖x‖ ‖y‖ by positivity)]
  · intro x y x' y'
    rw [D.add,←show (x,y) - (x',y') = (x-x',y-y') from rfl,hm]
  · intro u _ v _ x y hu
    change (P u-P v).1 = x
    rw [ha,hu]
    exact congr_arg Prod.fst (hg (x,y))
  intro u huu v hvv x y hu hn
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show 27*(1+K) ≤ price K L from le_add_of_nonneg_right (by positivity)) (by positivity))
  apply expand E hd _ _ hn (hb u huu) (hb v hvv)
  · rw [ha,hu]
    exact congr_arg Prod.fst (hg (x,y))
  intro z
  rw [ha,hu]
  have hg' : (g (x,y)).2 = y := congr_arg Prod.snd (hg (x,y))
  have hi := D.second (g (x,y)) z
  rw [hg'] at hi
  have h' := hc (x,y)
  rw [Prod.norm_def (x:=(x,y))] at h'
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith only [h']) (norm_nonneg _))

end Screen

end Select

end RobustWave
