module

public import Solution.SentSupport
public import Solution.ChartPrincipal
public import Solution.SmoothQuotient

/-! Vanishing scalar jets and calculus in the spatial coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}


theorem times (hf : Sm f) (hg : Sm g) : Sm (f*g) := hf.mul hg
theorem plus (hf : Sm f) (hg : Sm g) : Sm (f+g) := hf.add hg
theorem less (hf : Sm f) (hg : Sm g) : Sm (f-g) := hf.sub hg
theorem scale (hf : Sm f) (c : ℝ) : Sm (c • f) := contDiff_const.smul hf
theorem total {α : Type*} {s : Finset α} {F : α → V → ℝ} (hf : ∀ i, Sm (F i)) :
    Sm (∑ i ∈ s, F i) := by
  rw [show (∑ i ∈ s, F i) = fun x ↦ ∑ i ∈ s, F i x by ext; simp]
  exact ContDiff.sum fun i _ ↦ hf i

theorem δ_sub (hf : Sm f) (hg : Sm g) (v : V) : δ v (f-g) = δ v f - δ v g := by
  simp [sub_eq_add_neg,δ_add hf (show Sm (-g) from hg.neg)]

theorem δ_scale (hf : Sm f) (c : ℝ) (v : V) : δ v (c • f) = c • δ v f :=
  δ_const_mul hf v c

theorem δ_sum {α : Type*} {s : Finset α} {F : α → V → ℝ}
    (hf : ∀ i, Sm (F i)) (v : V) :
    δ v (∑ i ∈ s, F i) = ∑ i ∈ s, δ v (F i) := by
  funext x
  simp only [δ,Finset.sum_apply,fderiv_sum (fun i _ ↦ (hf i).differentiable (by simp) x),
    sum_apply]

theorem δ_swap (hf : Sm f) (v w : V) : δ v (δ w f) = δ w (δ v f) := by
  funext x
  have h : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  exact (c2_second h v w).trans (((h.isSymmSndFDerivAt (by norm_num)).eq _ _).trans
    (c2_second h w v).symm)

theorem δ_germ (he : f =ᶠ[𝓝 x] g) (v : V) : δ v f =ᶠ[𝓝 x] δ v g :=
  (he.fderiv (𝕜:=ℝ)).mono fun _ h ↦ DFunLike.congr_fun h v

structure Zero1 (f : V → ℝ) (x : V) : Prop where
  val : f x = 0
  first : ∀ u, δ u f x = 0

structure Zero2 (f : V → ℝ) (x : V)  : Prop extends Zero1 f x where
  second : ∀ u v, δ u (δ v f) x = 0

theorem Zero2.down (h : Zero2 f x) (v : V) : Zero1 (δ v f) x :=
  ⟨h.first _, fun u ↦ h.second u _⟩

theorem Zero1.product (h : Zero1 f x) (hf : Sm f) (hg : Sm g) (u v : V) :
    δ u (δ v (g*f)) x = g x * δ u (δ v f) x := by
  rw [δ_mul hg hf,δ_add (times hg (δ_reg hf v)) (times hf (δ_reg hg v)),δ_mul hg (δ_reg hf _),
    δ_mul hf (δ_reg hg _)]
  simp [h.val,h.first]

theorem Zero1.remove (h : Zero1 (r*f) x) (hf : Sm f) (hr : Sm r) (hn : r x ≠ 0) :
    Zero1 f x := by
  have hv := (mul_eq_zero.mp h.val).resolve_left hn
  refine ⟨hv,fun u ↦ ?_⟩
  have he := h.first u
  rw [δ_mul hr hf,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hv,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hn

theorem Zero2.remove (h : Zero2 (r*f) x) (hf : Sm f) (hr : Sm r) (hn : r x ≠ 0) :
    Zero2 f x := by
  have h₁ := h.toZero1.remove hf hr hn
  refine ⟨h₁,fun u v ↦ ?_⟩
  have he := h.second u v
  rw [h₁.product hf hr] at he
  exact (mul_eq_zero.mp he).resolve_left hn

end Recovery

end RobustWave
