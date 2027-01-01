module

public import Solution.FlatJet

/-! Linearity of the two-jet, including the contraction, and the gradient of the Lorentz square. -/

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

theorem bend_add (hf : Sm f) (hg : Sm g) (z : Flat d) :
    bend (f+g) z = bend f z + bend g z := by
  apply ContinuousLinearMap.ext; intro v
  simp only [add_apply,bend_eval,δ_add hf hg,grad_add (δ_reg hf _)
    (δ_reg hg _),smul_add,Finset.sum_add_distrib]
  abel

theorem bend_smul (hf : Sm f) (u : ℝ) (z : Flat d) : bend (u • f) z = u • bend f z := by
  apply ContinuousLinearMap.ext; intro v
  simp only [smul_apply,bend_eval,dir_smul hf,grad_smul (δ_reg hf _),
    smul_add,Finset.smul_sum,smul_comm u]

theorem jet_add (hf : Sm f) (hg : Sm g) (z : Flat d) :
    jet (f+g) z = jet f z + jet g z := by
  rw [jet,grad_add hf hg,bend_add hf hg]; rfl

theorem jet_smul (hf : Sm f) (u : ℝ) (z : Flat d) : jet (u • f) z = u • jet f z := by
  rw [jet,grad_smul hf,bend_smul hf]; rfl

theorem jet_sum {α : Type*} {A : Finset α} {F : α → Flat d → ℝ}
    (hf : ∀ i ∈ A, Sm (F i)) (z : Flat d) :
    jet (∑ i ∈ A, F i) z = ∑ i ∈ A, jet (F i) z := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have he := jet_add (f := 0) (g := 0) contDiff_const contDiff_const z
    rw [zero_add] at he; exact add_left_cancel (he.symm.trans (add_zero _).symm)
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Sm (F j) := fun j hj ↦ hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,jet_add (hf i (Finset.mem_insert_self ..))
      (sm_sum hs),ih hs]

theorem jet_congr (he : f =ᶠ[𝓝 z] g) : jet f z = jet g z := by
  have hg {f g : Flat d → ℝ} (h : f =ᶠ[𝓝 z] g) : grad f z = grad g z := by
    apply flat_ext <;> simp [grad_tm,grad_sp,δ,h.fderiv_eq]
  have hh (v : Flat d) : δ v f =ᶠ[𝓝 z] δ v g :=
    (he.fderiv (𝕜 := ℝ)).mono fun _ h ↦ congrArg (· v) h
  simp only [jet,he.eq_of_nhds,hg he,bend,hg (hh _)]

def flipT (p : Flat d) : Flat d := (-p.1,p.2)

theorem flip_smul (c : ℝ) (p : Flat d) : flipT (c • p) = c • flipT p := by
  simp [flipT]

theorem flip_norm (p : Flat d) : ‖flipT p‖ = ‖p‖ := by simp [flipT,Prod.norm_def]

theorem flip_sub (p q : Flat d) : flipT (p-q) = flipT p - flipT q := by
  apply Prod.ext <;> simp [flipT,sub_eq_add_neg,add_comm]

theorem form_mul (s t : ℝ) (p q : Flat d) :
    form (s • p) (t • q) = s*t*form p q := by
  simp [form,real_inner_smul_left,real_inner_smul_right]; ring

theorem form_of_grad (hf : Sm f) (hg : Sm g) (Ω : Set (Vec d)) (z : Flat d) :
    Lorentz.G (flat Ω) f g z = form (grad f z) (grad g z) := by
  rw [StarFront.Kernel.real_form hf hg]
  simp [form,PiLp.inner_apply,grad_tm,grad_sp,mul_comm]

theorem Q_fun (hf : Sm f) (Ω : Set (Vec d)) :
    Q (flat Ω) f = (∑ i : Fin d, (δ (0,axis i) f) * (δ (0,axis i) f)) +
      (-1 : ℝ) • (δ (1,0) f * δ (1,0) f) := by
  funext z
  simp [Q,StarFront.Kernel.real_form hf hf Ω,sub_eq_add_neg]

theorem Q_smooth (hf : Sm f) (Ω : Set (Vec d)) : Sm (Q (flat Ω) f) := by
  rw [Q_fun hf]
  exact (sm_sum fun _ _ ↦ (δ_reg hf _).mul (δ_reg hf _)).add
    (contDiff_const.smul ((δ_reg hf _).mul (δ_reg hf _)))

theorem grad_Q (hf : Sm f) (Ω : Set (Vec d)) (z : Flat d) :
    grad (Q (flat Ω) f) z = (2:ℝ) • bend f z (flipT (grad f z)) := by
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin d)), Sm (δ (0,axis i) f * δ (0,axis i) f) :=
    fun i _ ↦ (δ_reg hf _).mul (δ_reg hf _)
  rw [Q_fun hf,grad_add (sm_sum ha)
    (show Sm ((-1:ℝ) • (δ (1,0) f * δ (1,0) f)) from
      contDiff_const.smul ((δ_reg hf _).mul (δ_reg hf _))),
    grad_sum ha,grad_smul (f := δ (1,0) f * δ (1,0) f) ((δ_reg hf _).mul (δ_reg hf _))]
  simp only [grad_mul (δ_reg hf _) (δ_reg hf _),neg_smul,one_smul,bend_eval,flipT,
    grad_tm,grad_sp,two_smul ℝ,Finset.sum_add_distrib]
  module

end Select

end RobustWave
