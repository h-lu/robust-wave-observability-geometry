module

public import Solution.TangentModels

/-! Perturbing each model column independently, with an explicit total error budget. -/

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


def charge (d : ℕ) (r : ℝ) := number d * cost d r
theorem charge_nonneg (d : ℕ) (r : ℝ) : 0 ≤ charge d r :=
  mul_nonneg (by unfold number; positivity) (cost_nonneg _ _)

variable {C : Pencil d} {A : (I → ℝ) →ₗ[ℝ] Jet n}

structure Matches (C : Pencil d) (A : (I → ℝ) →ₗ[ℝ] Jet n) (M s : ℝ) : Prop where
  length : C.l = 1
  mass : C.N = 0
  nonneg : 0 ≤ M
  tol : 0 ≤ s
  small : charge d C.r * s ≤ 1/104
  columns : ∀ i, ∃ j, Makes A M j ∧ ‖j - trim E (model C i)‖ ≤ s

variable {E} (h : Matches E C A M s)
include h

theorem Matches.approx : Nonempty (Approx d (charge d C.r * M) A) := by
  obtain ⟨D⟩ := ideal C h.length h.mass
  choose j hj hs using h.columns
  choose a ha ha' using fun i ↦ (hj i)
  let m := fun x : Data n ↦ D.move (rowIn E x.1) (up E x.2)
  let b := fun x : Data n ↦ ∑ i, m x i • a i
  have hc (x : Data n) (i : ColumnIndex d) : |m x i| ≤ cost d C.r * ‖x‖ := by
    simpa only [row_norm,up_norm,Prod.norm_def (x:=x),m] using
      D.cost (rowIn E x.1) (up E x.2) i
  have ht (x : Data n) : ‖A (b x) - trim E (synth (model C) (m x))‖ ≤ ‖x‖/104 := by
    have hp (i) : ‖m x i • (j i - trim E (model C i))‖ ≤ cost d C.r * ‖x‖ * s := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc _ _) (hs i) (norm_nonneg _) (mul_nonneg (cost_nonneg _ _) (norm_nonneg x))
    simp only [b,synth,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,ha,
      ← Finset.sum_sub_distrib]
    simp only [smul_sub] at hp
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun i _ ↦ hp i).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have ho := mul_le_mul_of_nonneg_right h.small (norm_nonneg x)
    unfold charge number at ho
    linarith only [ho]
  have hy (x : Data n) :
      (trim E (synth (model C) (m x))).1 = x.1 ∧
      ∀ z, (trim E (synth (model C) (m x))).2 z = middle d x.2 z := by
    apply effect E
    have hh := D.effect (m x) 0 (rowIn E x.1) (up E x.2) (sub_zero _)
    rw [map_zero,sub_zero] at hh
    exact hh
  refine ⟨⟨b,?_,?_,?_,?_⟩⟩
  · intro x i
    simp only [b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hh (k) : |m x k * a k i| ≤ cost d C.r * ‖x‖ * M := by
      rw [abs_mul]
      exact mul_le_mul (hc _ _) (ha' _ _) (abs_nonneg _) (mul_nonneg (cost_nonneg _ _) (norm_nonneg x))
    apply (Finset.sum_le_sum fun k _ ↦ hh k).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,charge,number]
    exact le_of_eq (by ring)
  · intro x y
    have he : m x - m y = m (x-y) := by
      simp only [m,D.add,Prod.fst_sub,Prod.snd_sub,map_sub]
    simp only [b,←Finset.sum_sub_distrib,←sub_smul,←he,Pi.sub_apply]
  · intro x
    have hx := (norm_fst_le _).trans (ht x)
    rw [Prod.fst_sub,(hy x).1] at hx
    exact hx
  intro x z
  have hx := (norm_snd_le _).trans (ht x)
  rw [Prod.snd_sub] at hx
  rw [←(hy x).2 z,←sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end Screen

end Select

end RobustWave
