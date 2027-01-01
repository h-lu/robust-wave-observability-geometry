module

public import Solution.PowerDrop

/-! Triangular boundary trace equations and a support-preserving correction step. -/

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
theorem leading (hB : Admissible B) (hr : Factor B r) (k j : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ f, Nice f → ∃ g, Nice g ∧
      (op B)^[j] (r^(k+2*j) * f) = r^k * g ∧
      ∀ x ∈ frontier B.D, g x = c * f x := by
  induction j with
  | zero =>
    refine ⟨1,one_ne_zero,fun f hf ↦ ⟨f,hf,by simp,fun x _ ↦ by simp⟩⟩
  | succ j ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨c * -((↑(k+2*j)+2:ℝ)*(↑(k+2*j)+1)),mul_ne_zero hc (neg_ne_zero.mpr
      (by positivity)),fun f hf ↦ ?_⟩
    obtain ⟨g,hg,he,hl⟩ := h _ (drop_smooth hB hr.reg hf (k+2*j))
    refine ⟨g,hg,?_,fun x hx ↦ ?_⟩
    · rw [show k+2*(j+1)=k+2*j+2 by omega,
        Function.iterate_succ_apply,op_drop B hr.reg hf,he]
    · rw [hl _ hx,drop_lead hB hr _ _ hx,mul_assoc]

theorem higher (hB : Admissible B) (hr : Factor B r) (hf : Nice f)
    (h : 2*j < k) {x : X} (hx : x ∈ frontier B.D) :
    (op B)^[j] (r^k * f) x = 0 := by
  obtain ⟨_,_,hc⟩ := leading hB hr (k-2*j) j
  obtain ⟨g,_,he,_⟩ := hc f hf
  rw [Nat.sub_add_cancel h.le] at he
  rw [he,Pi.mul_apply,Pi.pow_apply,hr.on _ hx,zero_pow (by omega : k-2*j ≠ 0),zero_mul]

theorem correction (hB : Admissible B) (hr : Factor B r) (hf : Nice f) (h : Fits B p f) :
    ∃ g, Nice g ∧ Fits B (p+1) (f - r^(2*(p+1)) * g) ∧
      ∀ x, f =ᶠ[𝓝 x] 0 → g =ᶠ[𝓝 x] 0 := by
  obtain ⟨c,hc,h₀⟩ := leading hB hr 0 (p+1)
  let g := fun y ↦ (op B)^[p+1] f y / c
  have hg : Nice g := (iterate_smooth hB hf _).div_const _
  obtain ⟨a,_,ha,hc'⟩ := h₀ g hg
  rw [zero_add,pow_zero,one_mul] at ha
  refine ⟨g,hg,?_,fun x hx ↦ ?_⟩
  · intro j hj x hx
    rw [iterate_sub hB hf (g:=r^(2*(p+1))*g) ((hr.reg.pow _).mul hg),Pi.sub_apply]
    rcases Nat.eq_or_lt_of_le hj with rfl|hl
    · rw [ha,hc' x hx]
      unfold g
      field_simp
      ring
    · rw [h j (by omega) x hx,higher hB hr hg (by omega : 2*j < 2*(p+1)) hx,sub_zero]
  filter_upwards [iterate_zero B hx (p+1)] with y hy
  simp only [g,hy,Pi.zero_apply,zero_div]

end Compatible

end RobustWave
