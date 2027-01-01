module

public import Solution.FrameLoss

/-! Differentiating a square added to the measured Lorentz form. -/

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


theorem comm (f g : Site d → ℝ) (z : Site d) : A.mix f g z = A.mix g f z := by
  simp only [mix,form]
  rw [real_inner_comm,mul_comm]

theorem correction (f : Site d → ℝ) (hg : SmAt g z) (ha : SmAt a z) :
    A.mix f (g+a*a) z = A.mix f g z + 2*a z*A.mix f a z := by
  have h (i) : diff (A.vec i) (g+a*a) z =
      diff (A.vec i) g z + 2*a z*diff (A.vec i) a z := by
    have hd := (ha.differentiableAt (by simp)).hasFDerivAt
    have hh := (hg.differentiableAt (by simp)).hasFDerivAt.add (hd.mul hd)
    rw [diff,δ,hh.fderiv,add_apply,add_apply,smul_apply]
    simp only [smul_eq_mul,diff,δ]; ring
  have hh : A.first (g+a*a) z = A.first g z + (2*a z) • A.first a z := by
    apply slots
    intro i
    rw [map_add,map_smul,A.first_eq,A.first_eq,A.first_eq,h,smul_eq_mul]
  simp only [mix,form,hh,Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,
    inner_add_right,real_inner_smul_right,smul_eq_mul]
  ring

theorem square_delta (he : f = g+a*a) (hg : SmAt g z) (ha : SmAt a z) :
    A.square f z = A.square g z + 2*a z*(A.mix f a z + A.mix g a z) := by
  change A.mix f f z = A.mix g g z + _
  have h (b : Site d → ℝ) : A.mix b f z = A.mix b g z + 2*a z*A.mix b a z := by
    rw [he,A.correction _ hg ha]
  rw [h,A.comm f g,h g]
  ring

end Frame

end Rays.Measurement

end RobustWave
