module

public import Solution.RowFamily

/-! The regularized quotient loses one derivative even with an infinite dimensional parameter. -/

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
open Rays.Divide
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k : ℕ} {F G W : H → Vec d → ℝ} {p : H}


theorem Vary.change (h : Vary k F) {a : V → V} (ha : Sm a) :
    Vary k (fun p ↦ F p ∘ a) :=
  ContDiff.comp (g:=F.uncurry) (f:=fun z : H × V ↦ (z.1,a z.2)) h
    (contDiff_fst.prodMk ((ha.comp contDiff_snd).of_le (by simp)))

theorem Vary.avg (h : Vary k F) (J : Fiber V) :
    Vary k (fun p ↦ J.mean 0 (F p)) := by
  let W (z : H × V) (t : ℝ) := J.layer 0 (F z.1) (z.2,t)
  have hw : ContDiff ℝ k W.uncurry := by
    have he : W.uncurry = F.uncurry ∘ fun z : (H × V) × ℝ ↦
        (z.1.1,J.point (z.1.2,z.2)) := by
      ext1 z
      simp [W,Fiber.layer,Function.uncurry]
    rw [he]
    exact ContDiff.comp h ((contDiff_fst.comp contDiff_fst).prodMk
      ((J.point_reg.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).of_le (by simp)))
  exact ContDiff.parametric_integral (μ:=volume) (f:=W) (n:=k) isCompact_Icc
    (Ioc_subset_Icc_self (a:=(0:ℝ)) (b:=1)) (by simp) hw

theorem Vary.divide (h : Vary (k+1) F) (J : Straight r x) :
    Vary k (fun p ↦ J.divide (F p)) :=
  (((h.change J.back_reg).dir J.fiber.vec).avg J.fiber).change J.send_reg

theorem restore_C1 (J : Straight r x) :
    ∀ᶠ y in 𝓝 x, ∀ f, ContDiff ℝ 1 f → r y * J.divide f y = f y - f (J.foot y) := by
  filter_upwards [J.left,J.height] with y hy hh f hf
  let K := J.fiber
  let a := f ∘ J.back
  let z := J.send y
  have ha : ContDiff ℝ 1 a := hf.comp (J.back_reg.of_le (by simp))
  have hd (s : ℝ) : HasDerivAt (fun t ↦ a (K.point (z,t)))
      (K.height z * K.layer 0 (δ K.vec a) (z,s)) s := by
    have hu := (ha.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (K.transverse z s)
    simpa only [Fiber.layer,pow_zero,one_mul,δ,map_smul,smul_eq_mul] using! hu
  have hc : Continuous (δ K.vec a) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : Continuous (fun t ↦ K.height z * K.layer 0 (δ K.vec a) (z,t)) := by
    simp only [Fiber.layer,pow_zero,one_mul]
    exact continuous_const.mul (hc.comp (K.point_reg.continuous.comp
      (continuous_const.prodMk continuous_id)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hl.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,K.at_one,integral_const_mul] at he
  have hh' : a z = f y := congrArg f hy
  rw [hh'] at he
  rw [← hh]
  exact he

end Recovery

end RobustWave
