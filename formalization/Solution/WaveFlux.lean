module

public import Solution.OrbitEquation
public import Solution.LorentzProduct
public import Solution.PieceIntegral

/-! Differentiated scalar energy and its weighted flux on a smooth body. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WaveSpeed

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
  [MeasurableSpace X] {B : Body d X} [IsManifold 𝓘(ℝ,Vec d) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Lorentz
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec d)
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Fine" => ContMDiff Iₛ Iᵣ ∞
variable {a g : ℝ × X → ℝ} {χ : X → ℝ} {s t L : ℝ}


omit [IsManifold Iₘ ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem dot_eq (B : Body d X) (a g : ℝ × X → ℝ) (t : ℝ) (x : X) :
    dot B a g (t,x) = ∑ i, ∑ j, (metric B x (chartAt (Vec d) x x))⁻¹ i j *
      (spatialDiff x g (t,chartAt (Vec d) x x) (axis j) *
        spatialDiff x a (t,chartAt (Vec d) x x) (axis i)) := by
  simp only [dot,gradDot,chartGrad,sharp,map_sum,map_smul,smul_eq_mul,mul_assoc,spatialDiff]
  rfl

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem dot_deriv (B : Body d X) (ha : Fine a) (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ dot B a a (s,x)) (2 * dot B (dt a) a (t,x)) t := by
  have hy := mem_chart_target (Vec d) x
  have hh (i j : Fin d) := ((dt_spatialDiff ha hy t (axis j)).mul
    (dt_spatialDiff ha hy t (axis i))).const_mul ((metric B x (chartAt (Vec d) x x))⁻¹ i j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hh i j
  have he : dot B (dt a) a (t,x) = dot B a (dt a) (t,x) := gradDot_symm B _ _ x
  rw [two_mul,he]
  conv => enter [2,2]; rw [← he]
  simpa only [dot_eq,mul_add,Finset.sum_add_distrib] using! hs

def density (B : Body d X) (a : ℝ × X → ℝ) (z : ℝ × X) :=
  a z ^ 2 + dt a z ^ 2 + dot B a a z

def rate (B : Body d X) (a : ℝ × X → ℝ) (z : ℝ × X) :=
  2 * (a z * dt a z + dt a z * dt (dt a) z + dot B (dt a) a z)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem density_deriv (B : Body d X) (ha : Fine a) (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ density B a (s,x)) (rate B a (t,x)) t := by
  have h := (((time_hasDeriv ha t x).pow 2).add
    ((time_hasDeriv (dt_reg ha) t x).pow 2)).add (dot_deriv B ha x t)
  convert h using 1
  · rfl
  unfold rate
  norm_num
  ring

def energy (B : Body d X) (g a : ℝ × X → ℝ) (t : ℝ) :=
  ∫ x, g (t,x) * density B a (t,x) ∂B.vol

def changeRate (B : Body d X) (g a : ℝ × X → ℝ) (z : ℝ × X) :=
  dt g z * density B a z + g z * rate B a z

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem rate_cont (hB : Admissible B) (ha : Fine a) (hg : Fine g) :
    Continuous (changeRate B g a) := by
  have hd : Continuous (density B a) :=
    ((ha.continuous.pow 2).add ((dt_reg ha).continuous.pow 2)).add (dot_reg hB ha ha).continuous
  have hr : Continuous (rate B a) := continuous_const.mul
    (((ha.continuous.mul (dt_reg ha).continuous).add ((dt_reg ha).continuous.mul
      (dt_reg (dt_reg ha)).continuous)).add (dot_reg hB (dt_reg ha) ha).continuous)
  exact ((dt_reg hg).continuous.mul hd).add (hg.continuous.mul hr)

omit [SecondCountableTopology X] in
theorem energy_deriv (hB : Admissible B) (ha : Fine a) (hg : Fine g) (t : ℝ) :
    HasDerivAt (energy B g a) (∫ x, changeRate B g a (t,x) ∂B.vol) t := by
  have hd : Continuous (density B a) :=
    ((ha.continuous.pow 2).add ((dt_reg ha).continuous.pow 2)).add (dot_reg hB ha ha).continuous
  exact hB.deriv_integral (hg.continuous.mul hd) (rate_cont hB ha hg)
    (fun x r ↦ (time_hasDeriv hg r x).mul (density_deriv B ha x r)) t

end WaveSpeed

end RobustWave
