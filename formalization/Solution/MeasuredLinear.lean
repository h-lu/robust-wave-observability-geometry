module

public import Solution.MeasuredJet

/-! The sampled jet depends linearly on germs of smooth functions. -/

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
namespace Frame
variable (A : Frame d n)


theorem congr (he : f =ᶠ[𝓝 z] g) : A.sample l h f z = A.sample l h g z := by
  apply jet_ext
  · rw [value,value,he.eq_of_nhds]
  · intro i
    rw [grad,grad,(diff_congr _ he).eq_of_nhds]
  intro i j
  rw [bend,bend,(diff_congr _ (diff_congr _ he)).eq_of_nhds]

theorem add (hf : Sm f) (hg : Sm g) : A.sample l h (f+g) z =
    A.sample l h f z + A.sample l h g z := by
  apply jet_ext <;> simp only [Prod.fst_add,Prod.snd_add,add_apply,map_add,value,grad,bend,
    diff_add _ hf hg,diff_add _ (diff_reg (A.smooth _) hf) (diff_reg (A.smooth _) hg),
    Pi.add_apply,mul_add] <;> intros <;> trivial

theorem scale (hf : Sm f) (c : ℝ) : A.sample l h (c • f) z = c • A.sample l h f z := by
  apply jet_ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_apply,map_smul,value,grad,bend,
    diff_scale _ hf,diff_scale _ (diff_reg (A.smooth _) hf),Pi.smul_apply,smul_eq_mul] <;>
    intros <;> ring

theorem param (c : ℝ) : c • A.sample l h f z = A.sample l (c*h) f z := by
  apply jet_ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_apply,map_smul,value,grad,bend,
    smul_eq_mul,mul_assoc] <;> intros <;> trivial

theorem zero : A.sample l h 0 z = 0 := by
  have he := A.scale (l:=l) (h:=h) (z:=z) (f:=0) contDiff_const 0
  rwa [zero_smul,jzero_smul] at he

theorem sum {I : Type*} {S : Finset I} {F : I → Site d → ℝ}
    (hF : ∀ i ∈ S, Sm (F i)) :
    A.sample l h (∑ i ∈ S, F i) z = ∑ i ∈ S, A.sample l h (F i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,A.zero]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Sm (F j) := fun _ hj ↦ hF _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,A.add (hF i (Finset.mem_insert_self ..))
      (sm_sum hs),ih hs]

theorem affine {I : Type*} {S : Finset I} {F : I → Site d → ℝ}
    (hg : Sm g) (hF : ∀ i ∈ S, Sm (F i)) (u : I → ℝ)
    (he : f =ᶠ[𝓝 z] g + ∑ i ∈ S, u i • F i) :
    A.sample l h f z = A.sample l h g z + ∑ i ∈ S, u i • A.sample l h (F i) z := by
  have hu (i) (hi : i ∈ S) : Sm (u i • F i) := contDiff_const.smul (hF i hi)
  rw [A.congr he,A.add hg (sm_sum hu),A.sum hu]
  exact congr_arg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ A.scale (hF i hi) _)

end Frame

end Rays.Measurement

end RobustWave
