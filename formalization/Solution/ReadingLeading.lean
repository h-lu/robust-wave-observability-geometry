module

public import Solution.ReadingOrders

/-! Leading traces of compatible odd powers after the first recovery step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Face

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
variable {L : Directions (d+1) d} {J : Straight R x}
variable (W : Face B p r P L J)


open Compatible
local notation "drop" => dropCoeff B r

include W
omit [IsManifold Iₘ ∞ X] in
theorem higher_zero (a : X → ℝ) (k : ℕ) : Same R x (view p (r^(k+1)*a)) 0 := by
  filter_upwards [W.profile.near] with y hy hz
  simp [view,← hy.eval,hz]

theorem lead (a : X → ℝ) (k : ℕ) : Same R x (view p (drop k a))
    ((-((k+2:ℝ)*(k+1))) • view p a) := by
  filter_upwards [W.profile.near] with y hy hz
  exact drop_lead W.body W.factor _ _ (W.factor.zero (hy.eval.symm.trans hz))

theorem low (ha : Nice a) (hc : Coupled B p x 9 f (r*a)) (hg : Sm g)
    (he : Same R x (view p a) g) : L.long (J.divide f) x = L.long g x :=
  (hc.strip W ha).long W (by decide) hg he

theorem lifted (ha : Nice a) (hc : Coupled B p x 9 f (r^(k+3)*a)) :
    Coupled B p x 8 (J.divide f) (r^(k+2)*a) ∧
    Coupled B p x 6 (secondPart P J f) (r^k * drop (k+1) a) ∧
    Coupled B p x 6 (firstGain P J f) (r^k * (drop (k+1) a - drop k a)) := by
  have he : r^(k+3)*a = r*(r^(k+2)*a) := by rw [pow_succ',mul_assoc]
  have hu := (hc.turn he).strip W ((W.factor.reg.pow _).mul ha)
  have hb : Compatible.op B (r^(k+3)*a) = r*(r^k * drop (k+1) a) := by
    rw [op_drop B W.factor.reg ha (k+1),pow_succ' r k,mul_assoc]
  have hv := ((hc.shift W).turn hb).strip W
    ((W.factor.reg.pow _).mul (drop_smooth W.body W.factor.reg ha (k+1)))
  exact ⟨hu,hv,(hv.sub ((hu.shift W).turn (op_drop B W.factor.reg ha k))).turn (mul_sub ..).symm⟩

theorem first_zero (ha : Nice a) (hc : Coupled B p x 9 f (r^(k+3)*a)) :
    L.long (J.divide f) x = 0 := by
  rw [(W.lifted ha hc).1.long W (by decide) contDiff_const (W.higher_zero a (k+1))]
  exact L.long_zero (show Sm (0 : V → ℝ) from contDiff_const) ⟨⟨rfl,fun v ↦ by simp [δ]⟩,fun u v ↦ by
    rw [δ_const]
    simp [δ]⟩

theorem middle (ha : Nice a) (hc : Coupled B p x 9 f (r^3*a))
    (hg : Sm g) (he : Same R x (view p a) g) :
    L.short (firstGain P J f) x = (-4:ℝ) • L.short g x ∧ secondPart P J f x = -6*g x := by
  obtain ⟨_,hb,hh⟩ := W.lifted (k:=0) ha hc
  constructor
  · rw [← L.short_scale hg]
    apply hh.short W (by decide) (scale hg _)
    filter_upwards [W.lead a 1,W.lead a 0,he] with y hy ht hm hz
    have h₁ := hy hz
    have h₀ := ht hz
    simp only [view,Function.comp_apply,Pi.smul_apply,smul_eq_mul] at h₁ h₀
    simp only [view,Function.comp_apply,pow_zero,one_mul,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,h₁,h₀,←hm hz]
    norm_num
    ring
  rw [hb.val W,pow_zero,one_mul,drop_lead W.body W.factor _ _ W.wall,
    ← show a ((cₚ).symm x) = g x from he.self_of_nhds W.tangent.edge]
  norm_num


theorem highest (ha : Nice a) (hc : Coupled B p x 9 f (r^5*a)) :
    L.short (firstGain P J f) x = 0 ∧ nextGain P J f x = 64*a ((cₚ).symm x) ∧
      secondPart P J f x = 0 := by
  obtain ⟨_,hb,hh⟩ := W.lifted (k:=2) ha hc
  have hc' : Coupled B p x 4 (thirdPart P J f) (drop 1 (drop 3 a)) := by
    have he : Compatible.op B (Compatible.op B (r^5*a)) = r * drop 1 (drop 3 a) := by
      rw [op_drop B W.factor.reg ha 3,op_drop B W.factor.reg
        (drop_smooth W.body W.factor.reg ha 3) 1,pow_one]
    exact (((hc.shift W).shift W).turn he).strip W
      (drop_smooth W.body W.factor.reg (drop_smooth W.body W.factor.reg ha 3) 1)
  have hd := drop_smooth W.body W.factor.reg ha 3
  have he := drop_smooth W.body W.factor.reg ha 2
  have hp := ((hb.shift W).turn (op_drop B W.factor.reg hd 0)).val W
  have hq := ((hh.shift W).turn (op_drop B W.factor.reg (hd.sub he) 0)).val W
  refine ⟨?_,?_,?_⟩
  · rw [hh.short W (by decide) contDiff_const (W.higher_zero _ 1)]
    exact L.short_zero ⟨rfl,fun v ↦ by simp [δ]⟩
  · change thirdPart P J f x - P.op (secondPart P J f) x - P.op (firstGain P J f) x = _
    rw [hc'.val W,hp,hq]
    simp only [pow_zero,one_mul,drop_lead W.body W.factor _ _ W.wall]
    push_cast
    ring
  rw [hb.val W,Pi.mul_apply,Pi.pow_apply,W.factor.on _ W.wall]
  norm_num

end Recovery.Face

end RobustWave
