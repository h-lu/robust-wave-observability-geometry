module

public import Solution.FlatReading

/-! The normalized Lorentz size is exactly the four-term scalar in the repair formula. The identity does not rely on any wave equation. -/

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

def reading (j : Jet d) : Reading d :=
  ⟨j.1,(2:ℝ) • j.2 (flipT j.1.2)⟩

def samples (f H : Flat d → ℝ) (z : Flat d) : Jet d := (H z)⁻¹ • jet f z

theorem q_sample (hf : Sm f) (Ω : Set (Vec d)) (H : Flat d → ℝ) (z : Flat d) :
    (reading (samples f H z)).q = ((H z)⁻¹)^2 • grad (Q (flat Ω) f) z := by
  change (2:ℝ) • (((H z)⁻¹ • bend f z) (flipT ((H z)⁻¹ • grad f z))) = _
  rw [grad_Q hf,flip_smul,smul_apply,map_smul,pow_two,mul_smul]
  module

theorem size_eq (hf : Sm f) (Ω : Set (Vec d)) (H : Flat d → ℝ) (z : Flat d) :
    (reading (samples f H z)).size = size (flat Ω) f H z := by
  have hp : (reading (samples f H z)).p = (H z)⁻¹ • grad f z := rfl
  have hv : (reading (samples f H z)).v = (H z)⁻¹ * f z := rfl
  simp only [Reading.size,Reading.Q,Reading.S,Reading.Z,hp,hv,q_sample hf Ω,form_mul,
    size,Pi.add_apply,Pi.div_apply,Pi.pow_apply,S,Z,form_of_grad hf (Q_smooth hf Ω),
    form_of_grad (Q_smooth hf Ω) (Q_smooth hf Ω)]
  rw [show Q (flat Ω) f z = _ from form_of_grad hf hf Ω z]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem reading_cont : Continuous (fun j : Jet d ↦ (reading j).q) := by
  unfold reading flipT
  dsimp only
  fun_prop

end Select

end RobustWave
