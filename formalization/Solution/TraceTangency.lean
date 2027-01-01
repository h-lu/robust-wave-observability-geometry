module

public import Solution.FrameLorentz

/-! A tangential frame differentiates identities on a regular zero set through all orders. -/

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


def Along (a : Site d → ℝ) (z : Site d) (f g : Site d → ℝ) :=
  ∀ᶠ y in 𝓝 z, a y = 0 → f y = g y

def Tangent (a : Site d → ℝ) (z : Site d) :=
  ∀ᶠ y in 𝓝 z, Divide.Regular a y ∧ (a y = 0 → ∀ i, diff (A.vec i) a y = 0)

theorem Along.deriv (h : Along a z f g) (ha : Sm a) (hf : Sm f) (hg : Sm g)
    (hr : Divide.Regular a z) (hz : a z = 0) (u : Field d) (hu : diff u a z = 0) :
    diff u f z = diff u g z := by
  obtain ⟨M⟩ := hr.method ha
  have he : a*M.apply (f-g) =ᶠ[𝓝 z] f-g := by
    filter_upwards [M.divide _ h] with y hy
    exact hy (f-g) (hf.sub hg) (fun x hx he ↦ sub_eq_zero.mpr (hx he))
  have he' := (diff_congr u he).eq_of_nhds
  rw [diff_sub _ hf hg,diff_mul _ ha (M.reg (g:=f-g) (hf.sub hg)),Pi.add_apply,Pi.mul_apply,
    Pi.mul_apply,Pi.sub_apply,hz,hu,zero_mul,mul_zero,add_zero] at he'
  exact sub_eq_zero.mp he'.symm

theorem diff_along (h : Along a z f g) (ht : A.Tangent a z)
    (ha : Sm a) (hf : Sm f) (hg : Sm g) (i : Slot n) :
    Along a z (diff (A.vec i) f) (diff (A.vec i) g) := by
  unfold Along at *
  filter_upwards [h.eventually_nhds,ht] with y hy hh he
  exact Along.deriv hy ha hf hg hh.1 he _ (hh.2 he i)

theorem trace (h₀ : Along a z f g) (ht : A.Tangent a z)
    (ha : Sm a) (hf : Sm f) (hg : Sm g) (hz : a z = 0) :
    A.sample l h f z = A.sample l h g z := by
  apply jet_ext
  · rw [value,value,h₀.self_of_nhds hz]
  · intro i
    rw [grad,grad,(A.diff_along h₀ ht ha hf hg i).self_of_nhds hz]
  intro i j
  rw [bend,bend,(A.diff_along (A.diff_along h₀ ht ha hf hg i) ht ha
    (diff_reg (A.smooth _) hf) (diff_reg (A.smooth _) hg) j).self_of_nhds hz]

end Frame

end Rays.Measurement

end RobustWave
