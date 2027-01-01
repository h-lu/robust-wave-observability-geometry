module

public import Solution.BeamLocation

/-! Product rule for localized null plane waves in scalar Cartesian coordinates. -/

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

theorem plus_box (hf : Sm f) (hg : Sm g) (z : ℝ × Vec d) :
    scalarBox (f+g) z = scalarBox f z + scalarBox g z := by
  simp only [scalar_formula (show Sm (f+g) from hf.add hg),scalar_formula hf,scalar_formula hg,
    δ₂_add hf hg,Pi.add_apply,Finset.sum_add_distrib]
  ring

theorem prod_diag (hf : Sm f) (hg : Sm g) (v z : ℝ × Vec d) :
    δ₂ v v (f*g) z = δ₂ v v f z * g z + f z * δ₂ v v g z +
      2 * (δ v f z * δ v g z) := by
  rw [δ₂,δ_mul hf hg,δ_add (show Sm (f*δ v g) from hf.mul (δ_reg hg v))
    (show Sm (g*δ v f) from hg.mul (δ_reg hf v)),
    δ_mul hf (δ_reg hg v),δ_mul hg (δ_reg hf v)]
  simp only [Pi.add_apply,Pi.mul_apply,δ₂]
  ring

theorem prod_box (hf : Sm f) (hg : Sm g) (z : ℝ × Vec d) :
    scalarBox (f*g) z = scalarBox f z*g z + f z*scalarBox g z +
      2*((∑ j, δ (0,axis j) f z * δ (0,axis j) g z) - δ (1,0) f z * δ (1,0) g z) := by
  simp only [scalar_formula (show Sm (f*g) from hf.mul hg),scalar_formula hf,scalar_formula hg,
    prod_diag hf hg,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem scale_box (hf : Sm f) (a : ℝ) (z : ℝ × Vec d) :
    scalarBox ((fun _ ↦ a)*f) z = a * scalarBox f z := by
  rw [prod_box contDiff_const hf,scalar_formula (contDiff_const (c := a))]
  simp [δ₂,δ]

def covector (e : Vec d) : (ℝ × Vec d) →L[ℝ] ℝ :=
  (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ (Vec d)) - ContinuousLinearMap.fst ℝ ℝ (Vec d)

theorem covector_apply (e : Vec d) (z : ℝ × Vec d) : covector e z = ⟪e,z.2⟫ - z.1 := rfl

theorem cov_space (e : Vec d) (j : Fin d) : covector e (0,axis j) = e j := by
  simp [covector_apply,axis_dot]

theorem cov_time (e : Vec d) : covector e (1,0) = -1 := by simp [covector_apply]

theorem along (e : Vec d) (f : ℝ × Vec d → ℝ) (z : ℝ × Vec d) :
    (∑ j, δ (0,axis j) f z * e j) + δ (1,0) f z = δ (1,e) f z := by
  have h : (∑ j, e j • ((0,axis j) : ℝ × Vec d)) + (1,0) = (1,e) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    simp [Prod.snd_sum,sum_axis]
  rw [show δ (1,e) f z = fderiv ℝ f z (1,e) from rfl,← h,map_add,map_sum]
  simp only [δ,map_smul,smul_eq_mul,mul_comm]

theorem plane_box_rule {h : ℝ × Vec d → ℝ} (hf : Sm f) (hg : Sm g)
    (hh : ∀ v z, δ v g z = covector e v * h z)
    (hz : scalarBox g z = 0) :
    scalarBox (f*g) z = scalarBox f z*g z + 2*δ (1,e) f z*h z := by
  rw [prod_box hf hg,hz,← along e f z]
  simp only [hh,cov_space,cov_time,← mul_assoc,← Finset.sum_mul]
  ring

theorem null_mode {h : ℝ × Vec d → ℝ} (he : ‖e‖ = 1) (hg : Sm g) (hs : Sm h)
    (hh : ∀ v z, δ v g z = covector e v * h z)
    (hh' : ∀ v z, δ v h z = covector e v * f z) (z : ℝ × Vec d) :
    scalarBox g z = 0 := by
  have hd (v) : δ₂ v v g z = covector e v ^ 2 * f z := by
    have h₁ : δ v g = (fun _ ↦ covector e v)*h := funext (hh v)
    rw [δ₂,h₁,δ_const_mul hs]
    simp only [Pi.mul_apply,hh',sq,mul_assoc]
  rw [scalar_formula hg]
  simp only [hd,cov_space,cov_time,← Finset.sum_mul,← vec_sq,he]
  ring

end Beam

end RobustWave
