module

public import Solution.FrameRates
public import Solution.MeasuredQuadratic
public import Solution.CollapsedProduct

/-! The Lorentz form measured by a smooth frame, with directional identities valid on a germ. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Measurement

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer Select Lorentz.Repair
open Waves (Slot)
variable {n d : ℕ} {u v w : Site d → Site d} {f g a b : Site d → ℝ} {x y z : Site d}
  {l h r s : ℝ} {i j : Slot n}
local notation "slot" => Lorentz.Repair.entry
namespace Frame
variable (A : Frame d n)

variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {e : ℤ} {c : Bool} {F : Family ι (Vec d)} {L H : ι → ℝ}


def mix (f g : Site d → ℝ) (z : Site d) := form (A.first f z) (A.first g z)

theorem first_congr (he : f =ᶠ[𝓝 z] g) : A.first f =ᶠ[𝓝 z] A.first g := by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  apply slots
  intro i
  rw [A.first_eq,A.first_eq,(diff_congr _ hy).eq_of_nhds]

theorem square_congr (he : f =ᶠ[𝓝 z] g) : A.square f =ᶠ[𝓝 z] A.square g := by
  filter_upwards [A.first_congr he] with y hy
  rw [square,square,hy]

theorem q_local (hf : ∀ᶠ y in 𝓝 z, SmAt f y) :
    (reading (A.sample l h f z)).q = (h^2*l^3) • A.first (A.square f) z := by
  obtain ⟨u,hu,he⟩ := Waves.extend_germ hf
  rw [A.congr he.symm,A.q_eq hu,(A.first_congr (A.square_congr he)).eq_of_nhds]

theorem S_eq (hf : ∀ᶠ y in 𝓝 z, SmAt f y) :
    (reading (A.sample l h f z)).S = (h^3*l^4) * A.mix f (A.square f) z := by
  unfold Reading.S
  rw [A.q_local hf,show (reading (A.sample l h f z)).p = (h*l) • A.first f z from rfl,
    form_mul,mix]
  ring

theorem Z_eq (hf : ∀ᶠ y in 𝓝 z, SmAt f y) :
    (reading (A.sample l h f z)).Z = (h^4*l^6) * A.square (A.square f) z := by
  unfold Reading.Z
  rw [A.q_local hf,form_mul,square]
  ring

theorem mix_eq (f g : Site d → ℝ) :
    A.mix f g = (∑ i : Fin n, diff (A.vec (some i)) f * diff (A.vec (some i)) g) -
      diff (A.vec none) f * diff (A.vec none) g := by
  have h₁ (z) (f : Site d → ℝ) : (A.first f z).1 = diff (A.vec none) f z := A.first_eq f z none
  have h₂ (z) (f : Site d → ℝ) (i) :
      (A.first f z).2 i = diff (A.vec (some i)) f z := A.first_eq f z (some i)
  funext z
  simp [mix,form,h₁,h₂,PiLp.inner_apply,mul_comm]

theorem mix_jets {F' : Family ι (Vec d)} {e' : ℤ}
    (hf : Jets T e false F) (hg : Jets T e' false F') :
    Jets T (e+e') false (fun k ↦ A.mix (F k) (F' k)) := by
  have hh (i) := (jets_diff (A.smooth i) hf).mul (jets_diff (A.smooth i) hg)
  apply ((Jets.sum (s:=Finset.univ) (fun i _ ↦ hh (some i))).sub (hh none)).congr
  filter_upwards with k
  rw [A.mix_eq,Pi.sub_apply,Finset.sum_apply]
  exact EventuallyEq.rfl

end Frame

end Rays.Measurement

end RobustWave
