module

public import Solution.PowerTrace

/-! Localized odd leading data of every order with all requested compatibilities. -/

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
theorem odd_data (hB : Admissible B) (hr : Factor B r) (hf : Nice f) (k p : ℕ) :
    ∃ a, Nice a ∧ EqOn a f (frontier B.D) ∧ Fits B p (r^(2*k+1)*a) ∧
      ∀ x, f =ᶠ[𝓝 x] 0 → a =ᶠ[𝓝 x] 0 := by
  by_cases hk : p ≤ k
  · exact ⟨f,hf,fun _ _ ↦ rfl,fun j hj x hx ↦ higher hB hr hf (by omega) hx,fun _ ↦ id⟩
  have lt : k ≤ p := by omega
  clear hk
  induction p,lt using Nat.le_induction with
  | base =>
    exact ⟨f,hf,fun _ _ ↦ rfl,fun j hj x hx ↦ higher hB hr hf (by omega) hx,fun _ ↦ id⟩
  | succ p h ih =>
    obtain ⟨a,ha,he,hc,hz⟩ := ih
    obtain ⟨g,hg,hg',hv⟩ := correction hB hr (f:=r^(2*k+1)*a) ((hr.reg.pow _).mul ha) hc
    let j := 2*(p+1)-(2*k+1)
    have hj : 0 < j := by unfold j; omega
    refine ⟨a-r^j*g,ha.sub ((hr.reg.pow _).mul hg),?_,?_,?_⟩
    · intro x hx
      rw [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,hr.on _ hx,zero_pow hj.ne',zero_mul,sub_zero,he hx]
    · rw [mul_sub,← mul_assoc,← pow_add,show 2*k+1+j = 2*(p+1) by omega]
      exact hg'
    intro x hx
    have hh : r^(2*k+1)*a =ᶠ[𝓝 x] 0 := by
      filter_upwards [hz x hx] with y hy
      simp only [Pi.mul_apply,hy,Pi.zero_apply,mul_zero]
    filter_upwards [hv x hh,hz x hx] with y hy ha'
    simp only [Pi.sub_apply,ha',Pi.mul_apply,hy,Pi.zero_apply,mul_zero,sub_zero]

theorem off_wall (B : Body (d+1) X) (hf : ∀ x ∈ frontier B.D, f =ᶠ[𝓝 x] 0) (k : ℕ) :
    Fits B k f := fun j _ x hx ↦ (iterate_zero B (hf x hx) j).eq_of_nhds

end Compatible

end RobustWave
