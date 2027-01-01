module

public import Solution.ArcRecovery
public import Solution.PatternLift

/-! The real and imaginary parts of a massive plane wave generate the required jets at an arbitrary phase. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Real Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

def carrier (p : Flat d) (z : Flat d) := Complex.exp ((pairing p z : ℂ) * Complex.I)
def cosWave (p : Flat d) (z : Flat d) := cos (pairing p z)
def sinWave (p : Flat d) (z : Flat d) := sin (pairing p z)

theorem re_carrier (p : Flat d) (z : Flat d) : (carrier p z).re = cosWave p z := by
  simp [carrier,cosWave,Complex.exp_re]
theorem im_carrier (p : Flat d) (z : Flat d) : (carrier p z).im = sinWave p z := by
  simp [carrier,sinWave,Complex.exp_im]

theorem cosWave_reg (p : Flat d) : Sm (cosWave p) := contDiff_cos.comp (cov p).contDiff
theorem sinWave_reg (p : Flat d) : Sm (sinWave p) := contDiff_sin.comp (cov p).contDiff

theorem cosWave_D (p v : Flat d) : δ v (cosWave p) = -pairing p v • sinWave p := by
  funext x
  change fderiv ℝ (cos ∘ cov p) x v = _
  rw [((hasDerivAt_cos _).comp_hasFDerivAt x (cov p).hasFDerivAt).fderiv]
  simp [smul_apply,sinWave,cov_eval,mul_comm]
theorem sinWave_D (p v : Flat d) : δ v (sinWave p) = pairing p v • cosWave p := by
  funext x
  change fderiv ℝ (sin ∘ cov p) x v = _
  rw [((hasDerivAt_sin _).comp_hasFDerivAt x (cov p).hasFDerivAt).fderiv]
  simp [smul_apply,cosWave,cov_eval,mul_comm]

theorem cosWave_grad (p z : Flat d) :
    grad (cosWave p) z = -sinWave p z • p := by
  apply flat_ext <;> simp [grad_tm,grad_sp,cosWave_D,pairing_tm,pairing_sp,mul_comm]
theorem sinWave_grad (p z : Flat d) :
    grad (sinWave p) z = cosWave p z • p := by
  apply flat_ext <;> simp [grad_tm,grad_sp,sinWave_D,pairing_tm,pairing_sp,mul_comm]

theorem bend_pair (p z : Flat d) :
    z.1 • (p.1 • p) + ∑ i, z.2 i • (p.2 i • p) = tensor p p z := by
  simp only [tensor_eval,pairing_coord,smul_smul,add_smul,Finset.sum_smul,mul_comm]

theorem cosWave_bend (p z : Flat d) :
    bend (cosWave p) z = cosWave p z • -tensor p p := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [bend_eval,cosWave_D,grad_smul (sinWave_reg p),sinWave_grad,pairing_tm,pairing_sp]
  simp only [smul_apply,neg_apply,← bend_pair,smul_add,Finset.smul_sum,neg_add,Finset.sum_neg_distrib,
    neg_smul,smul_neg,smul_comm (cosWave p z)]

theorem sinWave_bend (p z : Flat d) :
    bend (sinWave p) z = sinWave p z • -tensor p p := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [bend_eval,sinWave_D,grad_smul (cosWave_reg p),cosWave_grad,pairing_tm,pairing_sp,
    smul_apply,neg_apply,← bend_pair,smul_add,Finset.smul_sum,neg_add,Finset.sum_neg_distrib,
    neg_smul,smul_neg,smul_comm (sinWave p z)]

theorem cosWave_jet (p z : Flat d) :
    jet (cosWave p) z = cosWave p z • cosine p - sinWave p z • sine p := by
  simp [jet,cosWave_grad,cosWave_bend,cosine,sine,firstJet,Prod.smul_mk,Prod.mk_sub_mk,smul_zero_bend]
theorem sinWave_jet (p z : Flat d) :
    jet (sinWave p) z = sinWave p z • cosine p + cosWave p z • sine p := by
  simp [jet,sinWave_grad,sinWave_bend,cosine,sine,firstJet,Prod.smul_mk,Prod.mk_add_mk,smul_zero_bend]

theorem rotate_jets {I : Type*} {A : (I → ℝ) →ₗ[ℝ] Jet d}
    {K freq l : ℝ} {e : Vec d} (hK : 0 ≤ K) (z : Flat d)
    (hc : Makes A K (jet (cosWave (phase freq l e)) z))
    (hs : Makes A K (jet (sinWave (phase freq l e)) z)) :
    Waves A (2*K) freq l e := by
  let p := phase freq l e
  have hx := hc.scale hK (show |cosWave p z| ≤ 1 from abs_cos_le_one _)
  have hy := hs.scale hK (show |sinWave p z| ≤ 1 from abs_sin_le_one _)
  have hu := hs.scale hK (show |cosWave p z| ≤ 1 from abs_cos_le_one _)
  have hv := hc.scale hK (show |sinWave p z| ≤ 1 from abs_sin_le_one _)
  have he : sinWave p z ^ 2 + cosWave p z ^ 2 = 1 := sin_sq_add_cos_sq _
  rw [two_mul]
  constructor
  · have hh := hx.add hy
    change Makes A (1*K+1*K) (cosWave p z • jet (cosWave p) z +
      sinWave p z • jet (sinWave p) z) at hh
    rw [one_mul,cosWave_jet,sinWave_jet,show _ + _ =
      (sinWave p z ^ 2 + cosWave p z ^ 2) • cosine p by module,he,one_smul] at hh
    exact hh
  · have hh := hu.sub hv
    change Makes A (1*K+1*K) (cosWave p z • jet (sinWave p) z -
      sinWave p z • jet (cosWave p) z) at hh
    rw [one_mul,cosWave_jet,sinWave_jet,show _ - _ =
      (sinWave p z ^ 2 + cosWave p z ^ 2) • sine p by module,he,one_smul] at hh
    exact hh

end Select

end RobustWave
