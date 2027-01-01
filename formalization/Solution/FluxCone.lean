module

public import Solution.WaveFlux

/-! A smooth outward moving cutoff absorbs the boundary of the localized energy integral. -/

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


def level (χ : X → ℝ) (L : ℝ) (z : ℝ × X) := χ z.2 - L*z.1
def cutoff (χ : X → ℝ) (L : ℝ) := smoothTransition ∘ level χ L

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [IsManifold Iₘ ∞ X] in
theorem level_reg (hχ : ContMDiff Iₘ Iᵣ ∞ χ) (L : ℝ) : Fine (level χ L) :=
  (hχ.comp contMDiff_snd).sub (contMDiff_const.mul contMDiff_fst)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [IsManifold Iₘ ∞ X] in
theorem cutoff_reg (hχ : ContMDiff Iₘ Iᵣ ∞ χ) (L : ℝ) : Fine (cutoff χ L) :=
  smoothTransition.contDiff.contMDiff.comp (level_reg hχ L)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem flux_le (B : Body d X) (hχ : ContMDiff Iₘ Iᵣ ∞ χ) (hL : 0 < L) (a : ℝ × X → ℝ)
    (z : ℝ × X) (hc : gradDot B χ χ z.2 ≤ L^2) :
    dt (cutoff χ L) z * density B a z ≤ 2 * dt a z * dot B (cutoff χ L) a z := by
  let f := fun x ↦ a (z.1,x)
  have he : dot B (level χ L) a z = gradDot B χ f z.2 := by
    let e := chartAt (Vec d) z.2
    have he : (fun x ↦ level χ L (z.1,x)) ∘ e.symm = fun y ↦ (χ ∘ e.symm) y - L*z.1 := rfl
    have h := ((field_reg_at (mem_chart_source (Vec d) z.2)
      (hχ z.2)).differentiableAt (by simp)).hasFDerivAt.sub_const (L*z.1)
    simp only [dot,gradDot]
    rw [he,h.fderiv]
  have hd : dt (level χ L) z = -L := by
    change deriv (fun r : ℝ ↦ χ z.2 - L*r) z.1 = -L
    simpa only [mul_one] using (((hasDerivAt_id' z.1).const_mul L).const_sub (χ z.2)).deriv
  have hh : -L * density B a z ≤ 2 * dt a z * gradDot B χ f z.2 := by
    have hu := (gradDot_cs B χ f z.2).trans
      (mul_le_mul_of_nonneg_right hc (gradDot_self_nonneg _ _ _))
    apply le_of_mul_le_mul_left _ hL
    change L * (-L * (a z ^ 2 + dt a z ^ 2 + gradDot B f f z.2)) ≤ _
    nlinarith only [hu,sq_nonneg (L * dt a z + gradDot B χ f z.2),sq_nonneg (L * a z)]
  unfold cutoff
  rw [dt_post (level_reg hχ L) smoothTransition.contDiff,
    dot_post B (level_reg hχ L) smoothTransition.contDiff,he,hd]
  linarith only [mul_le_mul_of_nonneg_left hh
    (smoothTransition.monotone.deriv_nonneg (x := level χ L z))]

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem rate_le (B : Body d X) (ha : Fine a) (hg : Fine g) (z : ℝ × X)
    (he : Lorentz.box B a z = a z)
    (h : dt g z * density B a z ≤ 2 * dt a z * dot B g a z) :
    changeRate B g a z ≤ 2 * greenTerm B
      ((fun x ↦ g (z.1,x)) * fun x ↦ dt a (z.1,x)) (fun x ↦ a (z.1,x)) z.2 := by
  unfold Lorentz.box spaceLap at he
  unfold changeRate rate greenTerm
  rw [gradDot_mul B (space_reg hg z.1) (space_reg (dt_reg ha) z.1),
    Pi.mul_apply,show lap B (fun x ↦ a (z.1,x)) z.2 = a z + dt (dt a) z from sub_eq_iff_eq_add.mp he]
  unfold dot at *
  simp only [Prod.mk.eta] at *
  linarith

end WaveSpeed

end RobustWave
