module

public import Solution.CylinderMode

/-! The radial derivative of the logarithm is minus the physical decay rate. Its second derivative gives the drift correction in the normalized operator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}

structure Rates (a : Row) (w : ℝ) (p q : Tone) (K : ℝ) : Prop where
  width : 0 < w
  scale : w⁻¹ = K*a 0
  start : p.k = K*a 1
  step : q.k-p.k = K*a 0*a 2

theorem dlog (w : ℝ) (p q : Tone) (x v : Cyl) :
    δ v (logAmp w p q) x = -w * (p.k+(q.k-p.k)*ramp (x.1/w)) * (v.1 / w) := by
  have hf : HasFDerivAt (fun y : Cyl ↦ y.1/w) (w⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x := by
    rw [show (fun y : Cyl ↦ y.1/w) = w⁻¹ • (Prod.fst : Cyl → ℝ) by
      ext; simp [div_eq_mul_inv,mul_comm]]
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_smul w⁻¹
  have e := (exponent_deriv w p.k q.k (x.1/w)).comp_hasFDerivAt x hf
  change fderiv ℝ (exponent w p.k q.k ∘ (fun y : Cyl ↦ y.1/w)) x v = _
  rw [e.fderiv]
  simp [div_eq_mul_inv,mul_comm]

theorem dlog_zero (w : ℝ) (p q : Tone) (v : Cyl) (h : v.1 = 0) :
    δ v (logAmp w p q) = 0 := by ext x; simp [dlog,h]

theorem Rates.dlog_r (H : Rates a w p q K) (L : Symbol) :
    δ er (logAmp w p q) = (fun _ ↦ -K)*((family L).J.b ∘ coords a w p q) := by
  ext x
  rw [dlog,H.step,H.start]
  change -w*(K*a 1+K*a 0*a 2*ramp (x.1/w))*(1/w) =
    -K*(a 1+a 0*a 2*ramp (x.1/w))
  field_simp [H.width.ne']

theorem Rates.ddlog (H : Rates a w p q K) (L : Symbol) (x : Cyl) :
    δ₂ er er (logAmp w p q) x =
      -K*(K*a 0)*δ (slow dir) (family L).J.b (coords a w p q x) := by
  have hc : Sm ((family L).J.b ∘ coords a w p q) := (family L).J.sb.comp (coords_reg _ _ _ _)
  rw [δ₂,H.dlog_r L,δ_const_mul hc,Pi.mul_apply,
    (radial_pull a w p q).first ((family L).J.sb.differentiable (by simp) _),
    along_scale,H.scale,← mul_assoc]

theorem Rates.radial_value (H : Rates a w p q K) (L : Symbol) {x : Cyl}
    (h : ContDiffAt ℝ ∞ (family L).wave (coords a w p q x)) :
    let z := coords a w p q x
    let f := (family L).wave
    let b := (family L).J.b
    δ₂ er er (shell L a w p q) x = Real.exp (logAmp w p q x) * K^2 *
      (a 0^2 * δ₂ (slow dir) (slow dir) f z -
      2 * a 0 * b z * δ (slow dir) f z +
      (b z ^ 2 - a 0 * δ (slow dir) b z) * f z) := by
  dsimp only
  have hf : ContDiffAt ℝ ∞ ((family L).wave ∘ coords a w p q) x :=
    h.comp _ (coords_reg _ _ _ _).contDiffAt
  rw [shell,δ₂_twist (logAmp_reg _ _ _).contDiffAt hf,H.ddlog L,H.dlog_r L,
    (radial_pull a w p q).first (h.differentiableAt (by simp)),(radial_pull a w p q).second h,
    along_scale,second_scale h,H.scale]
  simp only [Pi.mul_apply,Function.comp_apply]
  ring

end Layers

end RobustWave
