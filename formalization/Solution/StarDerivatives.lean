module

public import Solution.StarTangent

/-! The first two derivatives of an active spatial branch, viewed on spacetime. The strict curvature bound holds for both time signs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real
variable {d : ℕ} {K O D : Set (Vec d)} {p v w x y : Vec d}
    {a b c q r s t : ℝ}

variable {z : ℝ × Vec d}

theorem shifted_norm (p : Vec d) (z u : ℝ × Vec d) :
    Along (fun x ↦ ‖x.2-p‖^2) z u (2*⟪z.2-p,u.2⟫) (2*‖u.2‖^2) := by
  have he (x : ℝ × Vec d) :
      fderiv ℝ (fun y : ℝ × Vec d ↦ ‖y.2-p‖^2) x u = 2*⟪x.2-p,u.2⟫ := by
    rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const p).norm_sq.fderiv]
    simp [two_smul,two_mul,inner_sub_left]
  refine ⟨(ContDiff.norm_sq ℝ (contDiff_snd.sub contDiff_const)).contDiffAt,he z,?_⟩
  simp only [he]
  rw [((((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const p).inner ℝ
    (hasFDerivAt_const u.2 z)).const_mul 2).fderiv]
  simp [fderivInnerCLM_apply]

theorem shifted_dot (p v : Vec d) (z u : ℝ × Vec d) :
    Along (fun x ↦ ⟪v,x.2-p⟫) z u ⟪v,u.2⟫ 0 := by
  simp_rw [inner_sub_right]
  simpa using (Along.dot v z u).sub (Along.const z u ⟪v,p⟫)

def factor (c t : ℝ) := exp (-12*c*t)

theorem extra_along (p v : Vec d) (z u : ℝ × Vec d) (hc : 0 < c) :
    Along (fun x ↦ extra c ⟪v,x.2-p⟫) z u
      ((2*c*⟪v,z.2-p⟫ - (1+factor c ⟪v,z.2-p⟫))*⟪v,u.2⟫)
      ((2*c+12*c*factor c ⟪v,z.2-p⟫)*⟪v,u.2⟫^2) := by
  have hh := shifted_dot p v z u
  have he := (hh.const_mul (-12*c)).post (Real.contDiff_exp.contDiffAt (n := 2))
  simp only [Real.deriv_exp] at he
  have ht := ((Along.const z u 1).sub he).const_mul ((12*c)⁻¹)
  have hu := (hh.sq.const_mul c).sub (hh.add ht)
  simp only [extra,fall,factor,div_eq_inv_mul]
  apply hu.eq
  · field_simp
    ring
  · field_simp
    ring

theorem height_along (p v : Vec d) (z u : ℝ × Vec d)
    (hc : 0 < c) (hs : 1 < c * ⟪v,z.2-p⟫) (a : ℝ) :
    Along (fun x ↦ height a c v (x.2-p)) z u
      (-slopeAt v (z.2-p) c (1+factor c ⟪v,z.2-p⟫) u.2)
      (12*c*factor c ⟪v,z.2-p⟫*⟪v,u.2⟫^2 - 2*c*(‖u.2‖^2-⟪v,u.2⟫^2)) := by
  have hr := ((Along.const z u (2*a)).sub ((shifted_norm p z u).const_mul c)).add
    (extra_along p v z u hc)
  have he : (fun x : ℝ × Vec d ↦ height a c v (x.2-p)) =ᶠ[𝓝 z]
      (fun x ↦ raw a c v (x.2-p)) :=
    (near_raw hs a).comp_tendsto (continuousAt_snd.sub continuousAt_const).tendsto
  have hh : Along (fun x ↦ raw a c v (x.2-p)) z u
      (-slopeAt v (z.2-p) c (1+factor c ⟪v,z.2-p⟫) u.2)
      (12*c*factor c ⟪v,z.2-p⟫*⟪v,u.2⟫^2 - 2*c*(‖u.2‖^2-⟪v,u.2⟫^2)) :=
    hr.eq (by unfold slopeAt; ring) (by ring)
  refine ⟨hh.reg.congr_of_eventuallyEq he,by rw [he.fderiv_eq,hh.first],?_⟩
  have he' : (fun x ↦ fderiv ℝ (fun y : ℝ × Vec d ↦ height a c v (y.2-p)) x u) =ᶠ[𝓝 z]
      (fun x ↦ fderiv ℝ (fun y : ℝ × Vec d ↦ raw a c v (y.2-p)) x u) :=
    he.fderiv.mono fun _ hy ↦ DFunLike.congr_fun hy u
  rw [he'.fderiv_eq,hh.second]

theorem factor_mem (hs : 1 < c*s) : factor c s ∈ Ioc (0:ℝ) 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (by linarith)⟩

theorem axial (hv : ‖v‖ = 1) (x : Vec d) (c q : ℝ) : slopeAt v x c q v = q := by
  simp [slopeAt,hv,real_inner_comm x v]

theorem opposite (v x w : Vec d) (c q : ℝ) : slopeAt v x c q (-w) = -slopeAt v x c q w := by
  simp only [slopeAt,inner_neg_right]
  ring

end StarFront

end RobustWave
