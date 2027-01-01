module

public import Solution.TensorDerivative

/-! The spatial connection defines a multilinear correction in all space-time arguments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Covariant

open Lorentz.Repair Rays.Waves Packet
open Function (update)
open ContinuousMultilinearMap
variable {d n k : ℕ}
local notation "E" => ℝ × Vec d
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "slot" => Lorentz.Repair.entry
local notation "ML" n:max => MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ E) ℝ
local notation "CT" n:max => ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ
variable {s t : ℝ} {v w : Fin n → ℝ × Vec d} {z u : ℝ × Vec d}
  {A H : (Fin n → ℝ × Vec d) → ℝ} {F : ℝ × Vec d → (Fin n → ℝ × Vec d) → ℝ}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X] [MeasurableSpace X]
  {B : Body d X} {p q : X} {f : ℝ × X → ℝ} {x y : Vec d}
local notation "Iₑ" => 𝓘(ℝ, Vec d)
local notation "cₚ" => chartAt (Vec d) p
local notation "cₛ" => chartAt (Vec d) q


def Γ (B : Body d X) (p : X) (z v w : ℝ × Vec d) : ℝ × Vec d :=
  (0,gamma B p z.2 v.2 w.2)

theorem add_left (B : Body d X) (p : X) (z x y v : E) :
    Γ B p z (x+y) v = Γ B p z x v + Γ B p z y v := by
  apply Prod.ext
  · exact (zero_add _).symm
  simp only [Γ,Prod.snd_add]
  rw [gamma_axes,gamma_axes B p z.2 x.2 v.2,gamma_axes B p z.2 y.2 v.2]
  simp only [PiLp.add_apply,add_mul,add_smul,Finset.sum_add_distrib]

theorem add_right (B : Body d X) (p : X) (z v x y : E) :
    Γ B p z v (x+y) = Γ B p z v x + Γ B p z v y := by
  apply Prod.ext
  · exact (zero_add _).symm
  simp only [Γ,Prod.snd_add]
  rw [gamma_axes,gamma_axes B p z.2 v.2 x.2,gamma_axes B p z.2 v.2 y.2]
  simp only [PiLp.add_apply,mul_add,add_smul,Finset.sum_add_distrib]

theorem smul_left (B : Body d X) (p : X) (z v w : E) (c : ℝ) :
    Γ B p z (c • v) w = c • Γ B p z v w := by
  apply Prod.ext
  · exact (smul_zero c).symm
  simp only [Γ,Prod.smul_snd]
  rw [gamma_axes,gamma_axes B p z.2 v.2 w.2]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_assoc,mul_smul,Finset.smul_sum]

theorem smul_right (B : Body d X) (p : X) (z v w : E) (c : ℝ) :
    Γ B p z v (c • w) = c • Γ B p z v w := by
  apply Prod.ext
  · exact (smul_zero c).symm
  simp only [Γ,Prod.smul_snd]
  rw [gamma_axes,gamma_axes B p z.2 v.2 w.2]
  simp only [PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,←mul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm]

def term (B : Body d X) (p : X) (z : ℝ × Vec d) (i : Fin n)
    (A : (Fin n → ℝ × Vec d) → ℝ) (v : Fin (n+1) → ℝ × Vec d) :=
  A (update (Fin.tail v) i (Γ B p z (v 0) (Fin.tail v i)))

theorem Multi.correction (h : Multi A) (B : Body d X) (p : X) (z : E) (i : Fin n) :
    Multi (term B p z i A) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨⟨term B p z i A,?_,?_⟩,fun _ ↦ rfl⟩
  · intro inst v j x y
    have he : inst = instDecidableEqFin _ := Subsingleton.elim ..
    subst inst
    cases j using Fin.cases with
    | zero => simp only [term,Fin.tail_update_zero,Function.update_self,add_left,hM,M.map_update_add]
    | succ j =>
      simp only [term,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero j).symm]
      by_cases hh : j = i
      · subst j
        simp only [Function.update_self,Function.update_idem,add_right,hM,M.map_update_add]
      simp only [Function.update_of_ne (Ne.symm hh),Function.update_comm hh,hM,M.map_update_add]
  intro inst v j c x
  have he : inst = instDecidableEqFin _ := Subsingleton.elim ..
  subst inst
  cases j using Fin.cases with
  | zero =>
    simp only [term,Fin.tail_update_zero,Function.update_self,smul_left,hM,M.map_update_smul]
  | succ j =>
    simp only [term,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero j).symm]
    by_cases hh : j = i
    · subst j
      simp only [Function.update_self,Function.update_idem,smul_right,hM,M.map_update_smul]
    simp only [Function.update_of_ne (Ne.symm hh),Function.update_comm hh,hM,M.map_update_smul]

end Covariant

end RobustWave
