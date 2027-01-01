module

public import Solution.CompatibleResolvent

/-! The shifted Laplacian removes two powers of a defining function with an explicit nonzero leading coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Compatible

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet Rays
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
variable {p j k : ℕ} {a g f r : X → ℝ} {x : X}


omit [T2Space X] [BorelSpace X] [SecondCountableTopology X]
theorem grad_pow (B : Body (d+1) X) (hr : Nice r) (k : ℕ) (g : X → ℝ) (x : X) :
    gradDot B (r^(k+1)) g x = (k+1:ℝ) * r x ^ k * gradDot B r g x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,gradDot_mul B (a:=r^(k+1)) (hr.pow _) hr,ih,Pi.pow_apply,pow_succ]
    push_cast
    ring

theorem lap_pow (B : Body (d+1) X) (hr : Nice r) (k : ℕ) (x : X) :
    lap B (r^(k+2)) x = (k+2:ℝ) * r x ^ (k+1) * lap B r x +
      (k+2:ℝ)*(k+1)*r x^k * gradDot B r r x := by
  let q (t : ℝ) := t^(k+2)
  have he : r^(k+2) = q ∘ r := rfl
  have hd : deriv q = fun t ↦ (k+2:ℝ)*t^(k+1) := by
    funext t
    simp [q]
  rw [he,lap_post B hr (by unfold q; fun_prop),hd,
    ((hasDerivAt_pow (k+1) (r x)).const_mul (k+2:ℝ)).deriv]
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

def dropCoeff (B : Body (d+1) X) (r : X → ℝ) (k : ℕ) (g : X → ℝ) (x : X) :=
  r x ^ 2 * op B g x - g x * ((k+2:ℝ) * r x * lap B r x +
    (k+2:ℝ)*(k+1)*gradDot B r r x) - 2*(k+2:ℝ)*r x*gradDot B r g x

theorem op_drop (B : Body (d+1) X) (hr : Nice r) (hg : Nice g) (k : ℕ) :
    op B (r^(k+2) * g) = r^k * dropCoeff B r k g := by
  funext x
  rw [op,Pi.sub_apply,lap_mul B (a:=r^(k+2)) (hr.pow _) hg,lap_pow B hr,grad_pow B hr (k+1)]
  simp only [op,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,dropCoeff,pow_succ]
  push_cast
  ring

theorem drop_smooth (hB : Admissible B) (hr : Nice r) (hg : Nice g) (k : ℕ) :
    Nice (dropCoeff B r k g) :=
  (((hr.pow 2).mul (smooth hB hg)).sub (hg.mul
    (((contMDiff_const.mul hr).mul (hB.lap_smooth hr)).add
      (contMDiff_const.mul (hB.gradDot_smooth hr hr))))).sub
    ((contMDiff_const.mul hr).mul (hB.gradDot_smooth hr hg))

theorem drop_lead (hB : Admissible B) (hr : Factor B r) (g : X → ℝ) (k : ℕ)
    (hx : x ∈ frontier B.D) :
    dropCoeff B r k g x = -((k+2:ℝ)*(k+1)) * g x := by
  rw [dropCoeff,hr.on x hx,wall_gradient hB hr.reg hr.on hx,hr.slope _ hx]
  ring

end Compatible

end RobustWave
