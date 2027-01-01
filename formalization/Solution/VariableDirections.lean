module

public import Solution.AdaptedBasis

/-! Directional derivatives with variable coefficients. Iterating them retains every derivative of the frame. -/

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


abbrev Field (d : ℕ) := Site d → Site d
def diff (u : Field d) (f : Site d → ℝ) (x : Site d) := δ (u x) f x
def act (w : List (Field d)) (f : Site d → ℝ) := w.foldr diff f

theorem act_nil (f : Site d → ℝ) : act [] f = f := rfl
theorem act_head (w : List (Field d)) (u : Field d) (f : Site d → ℝ) :
    act (u::w) f = diff u (act w f) := rfl

theorem act_append (w v : List (Field d)) (f : Site d → ℝ) :
    act (w++v) f = act w (act v f) := by simp [act]

theorem diff_reg (hu : Sm u) (hf : Sm f) : Sm (diff u f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply hu

theorem diff_const (u : Field d) (c : ℝ) : diff u (fun _ ↦ c) = 0 :=
  funext fun _ ↦ congr_fun (δ_const _ _) _

theorem diff_mul (u : Field d) (hf : Sm f) (hg : Sm g) :
    diff u (f*g) = f*diff u g + g*diff u f :=
  funext fun z ↦ congr_fun (δ_mul hf hg (u z)) z

theorem diff_add (u : Field d) (hf : Sm f) (hg : Sm g) :
    diff u (f+g) = diff u f + diff u g :=
  funext fun z ↦ congr_fun (δ_add hf hg (u z)) z

theorem diff_sub (u : Field d) (hf : Sm f) (hg : Sm g) :
    diff u (f-g) = diff u f - diff u g := by
  ext z
  simp only [diff,δ,Pi.sub_apply]
  rw [fderiv_sub (hf.differentiable (by simp) _)
    (hg.differentiable (by simp) _),sub_apply]

theorem diff_scale (u : Field d) (hf : Sm f) (c : ℝ) :
    diff u (c • f) = c • diff u f :=
  funext fun z ↦ congr_fun (dir_smul hf c (u z)) z

theorem diff_congr (u : Field d) (he : f =ᶠ[𝓝 z] g) :
    diff u f =ᶠ[𝓝 z] diff u g := (he.fderiv (𝕜:=ℝ)).mono fun _ e ↦ DFunLike.congr_fun e _

theorem diff_sum {I : Type*} (u : Field d) {A : Finset I} {F : I → Site d → ℝ}
    (h : ∀ i ∈ A, Sm (F i)) : diff u (∑ i ∈ A, F i) = ∑ i ∈ A, diff u (F i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact diff_const _ 0
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Sm (F j) := fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,diff_add u (h i (Finset.mem_insert_self ..))
      (sm_sum hs),ih hs]

theorem diff_eq (u : Field d) (f : Site d → ℝ) :
    diff u f = ∑ i, (Lorentz.Repair.entry i ∘ u) * δ (basisST i) f := by
  funext z
  simp only [Finset.sum_apply,Pi.mul_apply,diff,δ,Function.comp_apply]
  conv_lhs => rw [←components (u z)]
  simp [map_sum]

end Rays.Measurement

end RobustWave
