module

public import Solution.RadialFrame

/-! First and second derivatives of length away from the diagonal, expressed without differentiating a square root at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}


section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E}
variable {f g : E → ℝ}

theorem squared_df (hf : SmAt f a) (hg : SmAt g a)
    (h : ∀ᶠ b in 𝓝 a, g b ^2 = 2 * f b) (c : E) :
    fderiv ℝ f a c = g a * fderiv ℝ g a c := by
  have he : (fun b ↦ g b * g b) =ᶠ[𝓝 a] (2:ℝ) • f := by
    filter_upwards [h] with b hb
    exact (sq _).symm.trans hb
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt
  have hh := DFunLike.congr_fun ((hd.fun_mul hd).unique
    (((hf.differentiableAt (by simp)).hasFDerivAt.const_smul (2:ℝ)).congr_of_eventuallyEq he)) c
  simp only [add_apply,smul_apply,smul_eq_mul] at hh
  linarith only [hh]

theorem squared_second (hf : SmAt f a) (hg : SmAt g a) {e : E}
    (h : ∀ᶠ b in 𝓝 a, fderiv ℝ f b e = g b * fderiv ℝ g b e) (c : E) :
    fderiv ℝ (fderiv ℝ f) a c e =
      g a * fderiv ℝ (fderiv ℝ g) a c e + fderiv ℝ g a c * fderiv ℝ g a e := by
  have he : (fun b ↦ fderiv ℝ f b e) =ᶠ[𝓝 a] fun b ↦ g b * fderiv ℝ g b e := h
  have ht := hg.fderiv_right (m:=∞) (by simp)
  have hj := ((ht.clm_apply (contDiffAt_const (c:=e))).differentiableAt (by simp)).hasFDerivAt
  rw [←df_fixed (hf.fderiv_right (m:=∞) (by simp)) c e, he.fderiv_eq,
    ((hg.differentiableAt (by simp)).hasFDerivAt.fun_mul hj).fderiv,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,df_fixed ht,mul_comm (fderiv ℝ g a c)]
end

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable (hB : Admissible B)
include hB

theorem Regular.near (h : A.Regular a) : ∀ᶠ b in 𝓝 a, A.Regular b :=
  h.1.near.and ((h.1.close.len_cont hB).eventually (lt_mem_nhds h.2))

theorem Regular.reg (h : A.Regular a) : SmAt A.len a := h.1.close.len_reg hB h.2

variable [IsManifold (Iₑ d) ∞ X]

theorem Regular.action_df (h : A.Regular a) (c : Phase d) :
    fderiv ℝ A.action a c = A.len a * fderiv ℝ A.len a c :=
  squared_df (h.1.close.reg hB) (h.reg hB) (h.1.mono fun _ hb ↦ hb.len_sq) c

theorem Regular.df (h : A.Regular a) (c : Phase d) :
    fderiv ℝ A.len a c = A.fy a c.2 - A.fx a c.1 := by
  apply mul_left_cancel₀ h.2.ne'
  rw [←h.action_df hB,h.1.close.df hB,h.left,h.right,map_smul (gForm B p a.2),
    map_smul (gForm B p a.1),smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_sub]
  rfl

def acc (B : Body d X) (p : X) (a c e : Phase d) : Phase d :=
  (gamma B p a.1 c.1 e.1,gamma B p a.2 c.2 e.2)

def lengthHess (A : Flight B p x) (a c e : Phase d) :=
  fderiv ℝ (fderiv ℝ A.len) a c e - fderiv ℝ A.len a (acc B p a c e)

theorem Regular.hessian (h : A.Regular a) (c e : Phase d) :
    A.len a * A.lengthHess a c e =
      A.second a c e - fderiv ℝ A.len a c * fderiv ℝ A.len a e := by
  have he : ∀ᶠ b in 𝓝 a, fderiv ℝ A.action b e = A.len b * fderiv ℝ A.len b e :=
    (h.near hB).mono fun _ hb ↦ hb.action_df hB e
  have hd := squared_second (h.1.close.reg hB) (h.reg hB) he c
  rw [lengthHess,←h.1.hessian hB,hd,h.action_df hB]
  unfold acc
  ring

end Flight

end Rays

end RobustWave
