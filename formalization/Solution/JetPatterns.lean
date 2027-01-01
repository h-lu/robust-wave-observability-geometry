module

public import Solution.JetSpan

/-! Sine and cosine identities for the massive dispersion relation. The value pattern has time-time component −N². -/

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
variable {A : (I → ℝ) →ₗ[ℝ] Jet d} {j k : Jet d} {M : ℝ}
variable {e : Vec d} {freq alt l : ℝ}

theorem smul_zero_bend (s : ℝ) : s • (0 : Bend d) = 0 := by
  apply ContinuousLinearMap.ext; intro x; simp

theorem sine_time (e : Vec d) (freq l : ℝ) :
    sine (phase freq l e) + sine (phase freq l (-e)) =
      (-2*freq) • firstJet (d := d) (1,0) := by
  simp [sine,phase,firstJet,smul_zero_bend,Prod.mk_add_mk,Prod.smul_mk]; ring

theorem sine_space (e : Vec d) (freq l : ℝ) :
    sine (phase freq l e) - sine (phase freq l (-e)) =
      (2*l) • firstJet (0,e) := by
  simp [sine,phase,firstJet,smul_zero_bend,Prod.mk_sub_mk,Prod.smul_mk]
  module

theorem cos_mix (e : Vec d) (freq l : ℝ) :
    cosine (phase freq l e) - cosine (phase freq l (-e)) =
      (2*freq*l) • secondJet (mix e) := by
  apply Prod.ext
  · simp [cosine,secondJet]
  apply ContinuousLinearMap.ext; intro z
  simp only [cosine,phase,secondJet,Prod.snd_sub,Prod.smul_snd,mix,sub_apply,neg_apply,smul_apply,add_apply,tensor_eval,
    pairing,inner_neg_left,real_inner_smul_left,inner_zero_left]
  apply Prod.ext
  · simp; ring
  · simp; module

theorem cos_even (e : Vec d) (h : freq^2 = l^2-M) :
    cosine (phase freq l e) + cosine (phase freq l (-e)) =
      (2:ℝ) • valueJet M - (2*l^2) • secondJet (diagonal e) := by
  apply Prod.ext
  · simp [cosine,valueJet,secondJet,Prod.smul_mk,Prod.mk_add_mk]
    norm_num
  apply ContinuousLinearMap.ext; intro z
  simp only [cosine,phase,secondJet,valueJet,diagonal,Prod.snd_add,Prod.snd_sub,Prod.smul_snd,
    sub_apply,neg_apply,smul_apply,add_apply,tensor_eval,
    pairing,inner_neg_left,real_inner_smul_left,inner_zero_left]
  apply Prod.ext
  · simp
    linear_combination -2*z.1*h
  · simp; module

theorem cos_diag (e : Vec d) (h : freq^2 = l^2-M) (h' : alt^2 = (2*l)^2-M) :
    cosine (phase freq l e) + cosine (phase freq l (-e)) -
    (cosine (phase alt (2*l) e) + cosine (phase alt (2*l) (-e))) =
      (6*l^2) • secondJet (diagonal e) := by
  rw [cos_even e h,cos_even e h']
  module

end Select

end RobustWave
