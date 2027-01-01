module

public import Solution.CoefficientBounds

/-! §6 in the Euclidean interior. Pairing, gradients and the second derivative represented as its contraction on a vector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
open Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {f g : Flat d → ℝ} {z x y p : Flat d} {u h : ℝ}

def readVec (a : ℝ) (b : Fin d → ℝ) : Flat d := (a,WithLp.toLp 2 b)

theorem flat_ext {a b : Flat d} (h : a.1 = b.1) (hs : ∀ i, a.2 i = b.2 i) : a = b :=
  Prod.ext h (by ext i; exact hs i)

def pairing (p x : Flat d) := p.1*x.1 + ⟪p.2,x.2⟫

theorem pairing_coord (p x : Flat d) :
    pairing p x = p.1*x.1 + ∑ i, p.2 i * x.2 i := by
  simp [pairing,PiLp.inner_apply,mul_comm]

def cov (p : Flat d) : Flat d →L[ℝ] ℝ :=
  (p.1 • ContinuousLinearMap.fst ℝ ℝ (Vec d)) +
    (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Vec d))

theorem cov_eval (p x : Flat d) : cov p x = pairing p x := rfl

theorem pairing_tm (p : Flat d) : pairing p (1,0) = p.1 := by simp [pairing]
theorem pairing_sp (p : Flat d) (i : Fin d) : pairing p (0,axis i) = p.2 i := by
  simp [pairing,axis,EuclideanSpace.inner_single_right]

def grad (f : Flat d → ℝ) (z : Flat d) : Flat d :=
  readVec (δ (1,0) f z) fun i ↦ δ (0,axis i) f z

theorem grad_tm (f : Flat d → ℝ) (z : Flat d) : (grad f z).1 = δ (1,0) f z := rfl
theorem grad_sp (f : Flat d → ℝ) (z : Flat d) (i) :
    (grad f z).2 i = δ (0,axis i) f z := rfl

theorem grad_pair (f : Flat d → ℝ) (z v : Flat d) : pairing (grad f z) v = δ v f z := by
  rw [pairing_coord]
  have he : v = v.1 • ((1,0) : Flat d) + ∑ i, v.2 i • ((0,axis i) : Flat d) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,sum_axis]
  conv_rhs => rw [he]
  simp only [grad_tm,grad_sp,δ,map_add,map_smul,map_sum,smul_eq_mul,mul_comm]

theorem grad_add (hf : Sm f) (hg : Sm g) (z : Flat d) :
    grad (f+g) z = grad f z + grad g z := by
  apply flat_ext <;> simp [grad_tm,grad_sp,δ_add hf hg]

theorem grad_mul (hf : Sm f) (hg : Sm g) (z : Flat d) :
    grad (f*g) z = f z • grad g z + g z • grad f z := by
  apply flat_ext <;> simp [grad_tm,grad_sp,δ_mul hf hg]

theorem sm_sum {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Finset α} {F : α → E → ℝ} (hf : ∀ i ∈ A, Sm (F i)) :
    Sm (∑ i ∈ A, F i) := by simpa only [← Finset.sum_apply] using ContDiff.sum hf

theorem dir_smul (hf : Sm f) (u : ℝ) (v : Flat d) : δ v (u • f) = u • δ v f :=
  δ_const_mul hf v u

theorem grad_smul (hf : Sm f) (u : ℝ) (z : Flat d) :
    grad (u • f) z = u • grad f z := by
  apply flat_ext <;> simp [grad_tm,grad_sp,dir_smul hf]

theorem grad_sum {α : Type*} {A : Finset α} {F : α → Flat d → ℝ}
    (hf : ∀ i ∈ A, Sm (F i)) (z : Flat d) :
    grad (∑ i ∈ A, F i) z = ∑ i ∈ A, grad (F i) z := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [grad,readVec,δ]; rfl
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Sm (F j) := fun j hj ↦ hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,grad_add (hf i (Finset.mem_insert_self ..))
      (sm_sum hs),ih hs]

abbrev Bend (d : ℕ) := Flat d →L[ℝ] Flat d
abbrev Jet (d : ℕ) := Row d × Bend d

def bend (f : Flat d → ℝ) (z : Flat d) : Bend d :=
  ((ContinuousLinearMap.fst ℝ ℝ (Vec d)).smulRight (grad (δ (1,0) f) z)) +
    ∑ i : Fin d, ((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec d))).smulRight (grad (δ (0,axis i) f) z)

theorem bend_eval (f : Flat d → ℝ) (z v : Flat d) : bend f z v =
    v.1 • grad (δ (1,0) f) z + ∑ i, v.2 i • grad (δ (0,axis i) f) z := by
  simp [bend]

def jet (f : Flat d → ℝ) (z : Flat d) : Jet d := ((f z,grad f z),bend f z)

end Select

end RobustWave
