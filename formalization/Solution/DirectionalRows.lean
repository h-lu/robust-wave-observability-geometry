module

public import Solution.SpatialRows

/-! Linear identities, a kernel test in coordinates, and joint continuity of the row arrays. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Directions

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays.Divide
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k : ℕ} {F G W : H → Vec d → ℝ} {p : H}
variable {m : ℕ} (L : Directions d m)


theorem act_sub (hf : Sm f) (hg : Sm g) (i) : L.act i (f-g) = L.act i f - L.act i g :=
  funext fun _ ↦ congrFun (δ_sub hf hg _) _

theorem act_scale (hf : Sm f) (c : ℝ) (i) : L.act i (c • f) = c • L.act i f :=
  funext fun _ ↦ congrFun (δ_scale hf c _) _

theorem short_sub (hf : Sm f) (hg : Sm g) (x : V) :
    L.short (f-g) x = L.short f x - L.short g x :=
  Prod.ext rfl (funext fun i ↦ congrFun (L.act_sub hf hg i) _)

theorem long_sub (hf : Sm f) (hg : Sm g) (x : V) :
    L.long (f-g) x = L.long f x - L.long g x := by
  apply Prod.ext (L.short_sub hf hg x)
  apply funext
  apply Sym2.ind
  intro i j
  simp only [long,Prod.snd_sub,Pi.sub_apply,Sym2.lift_mk,L.act_sub hf hg,
    L.act_sub (L.act_reg hf _) (L.act_reg hg _)]
  ring

theorem short_scale (hf : Sm f) (c : ℝ) (x : V) :
    L.short (c • f) x = c • L.short f x :=
  Prod.ext rfl (funext fun i ↦ congrFun (L.act_scale hf c i) _)

theorem long_scale (hf : Sm f) (c : ℝ) (x : V) :
    L.long (c • f) x = c • L.long f x := by
  apply Prod.ext (L.short_scale hf c x)
  apply funext
  apply Sym2.ind
  intro i j
  simp only [long,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Sym2.lift_mk,L.act_scale hf c,
    L.act_scale (L.act_reg hf _) c]
  ring

theorem short_zero (hz : Zero1 f x) : L.short f x = 0 :=
  Prod.ext hz.val (funext fun i ↦ hz.first (L.D i x))

theorem bend (hf : Sm f) (i j) (x : V) : L.act i (L.act j f) x =
    δ (L.D i x) (δ (L.D j x) f) x +
    δ (fderiv ℝ (L.D j) x (L.D i x)) f x := by
  have h : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  rw [show δ (L.D i x) (δ (L.D j x) f) x = _ from c2_second h _ _]
  have ha := ((hf.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  have he := ha.clm_apply (((L.reg j).differentiable (by simp) x).hasFDerivAt)
  exact (DFunLike.congr_fun he.fderiv _).trans (add_comm _ _)

theorem long_zero (hf : Sm f) (hz : Zero2 f x) : L.long f x = 0 := by
  apply Prod.ext (L.short_zero hz.toZero1)
  apply funext
  apply Sym2.ind
  intro i j
  simp [long,L.bend hf,hz.first,hz.second]

theorem std1 (h : (standard d).short f x = 0) : Zero1 f x := by
  refine ⟨congrArg Prod.fst h,fun u ↦ ?_⟩
  have he (i : I) : fderiv ℝ f x (e i) = 0 := congrFun (congrArg Prod.snd h) i
  rw [δ,← sum_axis u,map_sum]
  simp [he]

theorem std2 (hf : Sm f) (h : (standard d).long f x = 0) : Zero2 f x := by
  refine ⟨std1 (congrArg Prod.fst h),fun u v ↦ ?_⟩
  have h' : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  have he (i j : I) : fderiv ℝ (fderiv ℝ f) x (e i) (e j) = 0 :=
    (c2_second h' _ _).symm.trans ((standard_entry hf x i j).symm.trans
      (congrFun (congrArg Prod.snd h) s(i,j)))
  rw [show δ u (δ v f) x = _ from c2_second h' u v,← sum_axis u,← sum_axis v,
    map_sum,map_sum]
  simp [sum_apply,he]


theorem vary (hf : Vary (k+1) F) (i) : Vary k (fun p ↦ L.act i (F p)) := by
  have he (p : H) (x : V) : L.act i (F p) x = fderiv ℝ F.uncurry (p,x) (0,L.D i x) := by
    have hh := (ContDiff.differentiable hf (by simp) (p,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p x)
    exact DFunLike.congr_fun hh.fderiv _
  have h : ContDiff ℝ k (fderiv ℝ F.uncurry) := ContDiff.fderiv_right hf (by simp)
  unfold Vary Function.uncurry
  simp only [he]
  exact h.clm_apply (contDiff_const.prodMk (((L.reg i).comp contDiff_snd).of_le (by simp)))

theorem short_cont (hf : Vary 1 F) : Continuous (fun z : H × V ↦ L.short (F z.1) z.2) :=
  hf.cont.prodMk (continuous_pi fun i ↦ (L.vary (k:=0) hf i).cont)

theorem long_cont (hf : Vary 2 F) : Continuous (fun z : H × V ↦ L.long (F z.1) z.2) := by
  apply (L.short_cont (hf.lower (by decide))).prodMk
  apply continuous_pi
  apply Sym2.ind
  intro i j
  exact (((L.vary (k:=0) (L.vary (k:=1) hf j) i).cont).add
    (L.vary (k:=0) (L.vary (k:=1) hf i) j).cont).div_const _

end Recovery.Directions

end RobustWave
