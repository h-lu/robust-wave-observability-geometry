module

public import Solution.BeamTransport

/-! A real wave in either quadrature with an exact frequency-independent defect after the first transport correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Beam
open Layer Layers Metric Real
local notation "Sm" => ContDiff ℝ ∞
variable {d n : ℕ} {i : Fin n} {Ω K : Set (Vec d)} {e c x : Vec d}
  {b a t s : ℝ} {z : ℝ × Vec d} {φ : Vec d → ℝ} {χ f g : ℝ × Vec d → ℝ}

def waveArg (e : Vec d) (s a : ℝ) (z : ℝ × Vec d) := s * covector e z + a
def Cw (e : Vec d) (s a : ℝ) (z : ℝ × Vec d) := cos (waveArg e s a z)
def Sw (e : Vec d) (s a : ℝ) (z : ℝ × Vec d) := sin (waveArg e s a z)

theorem arg_reg (e : Vec d) (s a : ℝ) : Sm (waveArg e s a) :=
  (contDiff_const.mul (covector e).contDiff).add contDiff_const

theorem cos_reg (e : Vec d) (s a : ℝ) : Sm (Cw e s a) :=
  Real.contDiff_cos.comp (arg_reg e s a)

theorem sin_reg (e : Vec d) (s a : ℝ) : Sm (Sw e s a) :=
  Real.contDiff_sin.comp (arg_reg e s a)

theorem cos_der (e : Vec d) (s a : ℝ) (v z : ℝ × Vec d) :
    δ v (Cw e s a) z = covector e v * (-s * Sw e s a z) := by
  have h := ((((covector e).hasFDerivAt (x := z)).const_mul s).add_const a).cos
  unfold δ Cw Sw waveArg
  rw [h.fderiv,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul]
  ring

theorem sin_der (e : Vec d) (s a : ℝ) (v z : ℝ × Vec d) :
    δ v (Sw e s a) z = covector e v * (s * Cw e s a z) := by
  have h := ((((covector e).hasFDerivAt (x := z)).const_mul s).add_const a).sin
  unfold δ Cw Sw waveArg
  rw [h.fderiv,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul]
  ring

theorem scaled_null (he : ‖e‖ = 1) (hf : Sm f) (hg : Sm g)
    (h : ∀ v z, δ v f z = covector e v * (s*g z))
    (h' : ∀ v z, δ v g z = covector e v * (a*f z)) (z : ℝ × Vec d) :
    scalarBox f z = 0 := by
  refine null_mode (h := (fun _ ↦ s)*g) (f := fun y ↦ s*(a*f y)) he hf
    (contDiff_const.mul hg) h (fun v y ↦ ?_) z
  rw [δ_const_mul hg,Pi.mul_apply,h']
  ring

def packet (e : Vec d) (s a : ℝ) (f : ℝ × Vec d → ℝ) :=
  (fun _ ↦ s) * (f * Cw e s a) + correct f * Sw e s a

theorem packet_reg (e : Vec d) (s a : ℝ) (hf : Sm f) : Sm (packet e s a f) :=
  (contDiff_const.mul (hf.mul (cos_reg _ _ _))).add ((correct_reg hf).mul (sin_reg _ _ _))

theorem packet_box (b : ℝ) (c : Vec d) (he : ‖e‖ = 1) (hφ : Sm φ)
    (s a : ℝ) (z : ℝ × Vec d) :
    scalarBox (packet e s a (amplitude b c e φ)) z =
      scalarBox (correct (amplitude b c e φ)) z * Sw e s a z := by
  have hc := cos_reg e s a
  have hs := sin_reg e s a
  have hc' := cos_der e s a
  have hs' := sin_der e s a
  have h₁ := scaled_null he hc hs hc' hs' z
  have h₂ := scaled_null he hs hc hs' hc' z
  have hf := amp_reg b c e hφ
  have hf' : Sm (amplitude b c e φ * Cw e s a) := hf.mul hc
  have hh : Sm ((fun _ ↦ s) * (amplitude b c e φ * Cw e s a)) := contDiff_const.mul hf'
  have hg : Sm (correct (amplitude b c e φ) * Sw e s a) := (correct_reg hf).mul hs
  rw [packet,plus_box hh hg,scale_box hf',plane_box_rule hf hc (h := fun y ↦ -s*Sw e s a y)
    hc' h₁,plane_box_rule (correct_reg hf) hs (h := fun y ↦ s*Cw e s a y) hs' h₂,
    amp_deriv b c e hφ,correction_deriv b c e hφ,Pi.zero_apply]
  ring

theorem packet_recover (e : Vec d) (s : ℝ) (f : ℝ × Vec d → ℝ) (z : ℝ × Vec d) :
    s*f z = packet e s 0 f z * Cw e s 0 z - packet e s (π/2) f z * Sw e s 0 z := by
  simp only [packet,Cw,Sw,waveArg,Pi.add_apply,Pi.mul_apply,add_zero,cos_add_pi_div_two,
    sin_add_pi_div_two]
  linear_combination -(s*f z) * Real.cos_sq_add_sin_sq (s * covector e z)

end Beam

end RobustWave
