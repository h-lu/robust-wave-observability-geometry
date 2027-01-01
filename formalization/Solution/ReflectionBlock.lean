module

public import Solution.Statement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Finite moment corrections for a smooth extension. A dilation of a Vandermonde system keeps the designated moment and makes the lower absolute moments summably small. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Reflect

open Metric Real TopologicalSpace
open scoped Matrix
variable {k n : ℕ}


structure Block (n : ℕ) where
  s : Fin (n+1) → ℝ
  a : Fin (n+1) → ℝ
  neg : ∀ i, s i ≤ -1

def Block.moment (A : Block n) (k : ℕ) := ∑ i, A.a i * A.s i ^ k
def Block.norm (A : Block n) (k : ℕ) := ∑ i, |A.a i * A.s i ^ k|

def node (i : Fin (n+1)) : ℝ := -((i:ℕ):ℝ) - 1

theorem node_neg (i : Fin (n+1)) : node i ≤ -1 := by
  unfold node
  linarith [Nat.cast_nonneg (α:=ℝ) (i:ℕ)]

theorem basic (n : ℕ) (r : ℝ) :
    ∃ A : Block n, ∀ k ≤ n, A.moment k = if k = n then r else 0 := by
  let M := (Matrix.vandermonde (node (n:=n)))ᵀ
  have hin : Function.Injective (node (n:=n)) := by
    intro i j he
    apply Fin.ext
    unfold node at he
    exact_mod_cast (show ((i:ℕ):ℝ) = (j:ℕ) by linarith)
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero,show M = _ from rfl,Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hin
  let v : Fin (n+1) → ℝ := fun i ↦ if (i:ℕ) = n then r else 0
  let a := M⁻¹ *ᵥ v
  have he : M *ᵥ a = v := by
    rw [show a = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM,Matrix.one_mulVec]
  refine ⟨⟨node,a,node_neg⟩,fun k hk ↦ ?_⟩
  have h := congrFun he ⟨k,hk.trans_lt (Nat.lt_succ_self _)⟩
  simpa only [Block.moment,Matrix.mulVec,dotProduct,M,Matrix.transpose_apply,
    Matrix.vandermonde_apply,mul_comm,v] using h

namespace Block
variable (A : Block n) {L : ℝ}

theorem size (i : Fin (n+1)) : 1 ≤ |A.s i| :=
  le_trans (neg_le_neg (A.neg i) |>.trans' (by simp)) (neg_le_abs _)

def stretch (h : 1 ≤ L) : Block n where
  s i := L * A.s i
  a i := A.a i / L^n
  neg i := (mul_le_mul_of_nonneg_left (A.neg i) (zero_le_one.trans h)).trans (by linarith)

theorem stretch_moment (h : 1 ≤ L) (k : ℕ) :
    (A.stretch h).moment k = (L^k / L^n) * A.moment k := by
  unfold moment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [stretch,mul_pow]; ring

theorem stretch_norm (h : 1 ≤ L) (hk : k < n) :
    (A.stretch h).norm k ≤ A.norm n / L := by
  have hL : 0 < L := by linarith
  rw [norm,norm,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  simp only [stretch,abs_mul,abs_div,abs_pow,abs_of_pos hL]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hL]
  calc
    _ = |A.a i| * (L^(k+1) * |A.s i|^k) := by ring
    _ ≤ |A.a i| * (L^n * |A.s i|^n) := by
      gcongr
      · exact hk
      · exact A.size i
    _ = _ := by ring

theorem norm_nonneg (k : ℕ) : 0 ≤ A.norm k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end Block

theorem adjust (n : ℕ) (r : ℝ) :
    ∃ A : Block n, A.moment n = r ∧ ∀ k < n, A.moment k = 0 ∧ A.norm k ≤ (1/2:ℝ)^n := by
  obtain ⟨A,hA⟩ := basic n r
  let L := max 1 (A.norm n / (1/2:ℝ)^n)
  have h : 1 ≤ L := le_max_left ..
  have hL : 0 < L := zero_lt_one.trans_le h
  refine ⟨A.stretch h,?_,fun k hk ↦ ⟨?_,(A.stretch_norm h hk).trans ?_⟩⟩
  · rw [Block.stretch_moment,hA n le_rfl,div_self (by positivity),one_mul,ite_eq_left rfl]
  · rw [Block.stretch_moment,hA k hk.le,ite_eq_right hk.ne,mul_zero]
  rw [div_le_iff₀ hL,mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (1/2:ℝ)^n)).mp (le_max_right ..)

end Reflect

end RobustWave
