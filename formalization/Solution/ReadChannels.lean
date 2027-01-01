module

public import Solution.ChoicePoint

/-! Scalar components of the normalized reading in the flat chart. The derivative component for the Lorentz square differentiates the numerator before division. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront

abbrev Coord (d : ℕ) := Option (Fin d)
abbrev Channel (d : ℕ) := Bool × Option (Coord d)
def direction (k : Coord d) : Flat d := k.elim (1,0) fun j ↦ (0,axis j)
def component (x : Flat d) (k : Coord d) : ℝ := k.elim x.1 fun j ↦ x.2 j
def readRow (x : Row d) (k : Option (Coord d)) : ℝ := k.elim x.1 (component x.2)
def readChan (x : Reading d) (k : Channel d) : ℝ :=
  if k.1 then readRow (x.Q,x.q) k.2 else readRow x.row k.2

def entry (k : Option (Coord d)) (f : Flat d → ℝ) : Flat d → ℝ :=
  k.elim f (fun v ↦ δ (direction v) f)

def channel (Ω : Set (Vec d)) (k : Channel d) (f H : Flat d → ℝ) :=
  if k.1 then entry k.2 (Lorentz.Repair.Q (flat Ω) f) / H^2 else entry k.2 f / H

variable {f g : Flat d → ℝ}
theorem entry_congr (he : f =ᶠ[𝓝 z] g) (k : Option (Coord d)) :
    entry k f z = entry k g z := by
  cases k with
  | none => exact he.eq_of_nhds
  | some v => exact DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) _

theorem channel_congr (he : f =ᶠ[𝓝 z] g) (Ω : Set (Vec d)) (k : Channel d) (H : Flat d → ℝ) :
    channel Ω k f H z = channel Ω k g H z := by
  have hq : Lorentz.Repair.Q (flat Ω) f =ᶠ[𝓝 z] Lorentz.Repair.Q (flat Ω) g :=
    G_germ _ he he
  unfold channel
  split
  · simp only [Pi.div_apply,entry_congr hq]
  · simp only [Pi.div_apply,entry_congr he]

theorem row_entry (f : Flat d → ℝ) (a : ℝ) (k : Option (Coord d)) (z : Flat d) :
    readRow (a⁻¹ * f z, a⁻¹ • grad f z) k = entry k f z / a := by
  rw [div_eq_inv_mul]
  rcases k with _|(_|i) <;> rfl

theorem channel_read (hf : Sm f) (Ω : Set (Vec d)) (k : Channel d) (H : Flat d → ℝ) (z : Flat d) :
    readChan (reading (samples f H z)) k = channel Ω k f H z := by
  have hq : (reading (samples f H z)).Q = (H z ^ 2)⁻¹ * Lorentz.Repair.Q (flat Ω) f z := by
    change form ((H z)⁻¹ • grad f z) ((H z)⁻¹ • grad f z) = _
    rw [form_mul,Lorentz.Repair.Q,form_of_grad hf hf Ω,pow_two,mul_inv]
  unfold readChan channel
  split
  · rw [hq,q_sample hf Ω,inv_pow,Pi.div_apply,Pi.pow_apply]
    exact row_entry .. 
  · exact row_entry ..

namespace Batch
variable (A : Batch P)

theorem read_eq (hz : 0 < P.h z) (Ω : Set (Vec d)) (u : Coeff P) (k : Channel d) :
    readChan (A.readAt z u) k = channel Ω k (A.trial u) A.H z := by
  have he := A.trial_model u hz
  rw [readAt,sampleAt,show samples (A.trial u) A.H z = samples (A.model u z) A.H z by
    rw [samples,samples,jet_congr he],channel_read (A.model_reg u z) Ω,channel_congr he]
end Batch

end Packet

end RobustWave
