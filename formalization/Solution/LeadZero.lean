module

public import Solution.PureRemainder

/-! At a critical angular zero the cutoff has nonzero slow derivative. If both leading cosine contributions vanish, a surviving sine gives a nonzero angular derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞
namespace Family
variable (P : Family E) {z : Point E}

structure Cut (P : Family E) : Prop where
  slope : ∀ x, P.A x ≠ 0 → P.B x ≠ 0 → δ P.dir P.A x ≠ 0
  edge : ∀ x, P.A x = 0 ∨ P.B x = 0 → x ∈ closure P.pure

theorem sum (x : E) : P.A x + P.B x = 1 := congrFun P.ends.sum x
theorem dsum (x : E) : δ P.dir P.A x + δ P.dir P.B x = 0 := by
  change (δ P.dir P.A + δ P.dir P.B) x = _
  rw [← δ_add P.ends.left P.ends.right,P.ends.sum]
  exact congrFun (δ_const (E := E) 1 P.dir) x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem component_zero {a t : ℝ} (ha : a * Real.cos t = 0)
    (hb : -a * Real.sin t = 0) : a = 0 := by
  by_contra h
  have hc := (mul_eq_zero.mp ha).resolve_left h
  have hs := (mul_eq_zero.mp hb).resolve_left (neg_ne_zero.mpr h)
  simpa [hs,hc] using Real.sin_sq_add_cos_sq t

theorem left_zero (he : P.ε z.1 = 0) (ha : P.a₁ z = 0) (hp : P.J.w₁ P.h z = 0) :
    P.A z.1 = 0 := component_zero ((P.left_val z).symm.trans ha)
      (by rwa [P.grad₁ he,P.a₁i] at hp)

theorem right_zero (he : P.ε z.1 = 0) (hb : P.a₂ z = 0) (hq : P.J.w₂ P.h z = 0) :
    P.B z.1 = 0 := component_zero ((P.right_val z).symm.trans hb)
      (by rwa [P.grad₂ he,P.a₂j] at hq)

theorem nontrivial (he : P.ε z.1 = 0) (hz : P.h z = 0) (ha : P.a₁ z = 0) :
    P.J.w₁ P.h z ≠ 0 ∨ P.J.w₂ P.h z ≠ 0 := by
  by_contra! e
  have hb := P.pieces he hz
  rw [ha,zero_add] at hb
  have h := P.sum z.1
  rw [P.left_zero he ha e.1,P.right_zero he hb e.2] at h
  simp at h

theorem critical (hc : P.Cut) (he : P.ε z.1 = 0) (hz : P.h z = 0)
    (hp : P.J.w₁ P.h z = 0) (hq : P.J.w₂ P.h z = 0) :
    δ P.J.t P.h z ≠ 0 := by
  have ha : P.a₁ z ≠ 0 := fun ha ↦ (P.nontrivial he hz ha).elim
    (fun h ↦ h hp) (fun h ↦ h hq)
  have hb : P.a₂ z ≠ 0 := fun hb ↦ ha (by simpa [hb] using P.pieces he hz)
  rw [P.left_val] at ha
  rw [P.right_val] at hb
  have hd := hc.slope _ (left_ne_zero_of_mul ha) (left_ne_zero_of_mul hb)
  have hh := P.pieces he hz
  rw [P.left_val,P.right_val] at hh
  have hne : Real.cos z.2.1 ≠ Real.cos z.2.2 := by
    intro ht
    rw [← ht,← add_mul,P.sum,one_mul] at hh
    exact right_ne_zero_of_mul ha hh
  change δ (slow P.dir) P.h z ≠ _
  rw [P.dt,he,zero_mul,add_zero,eq_neg_of_add_eq_zero_right (P.dsum _),neg_mul,
    ← sub_eq_add_neg,← mul_sub]
  exact mul_ne_zero hd (sub_ne_zero.mpr hne)

theorem nonsingular (he : P.ε z.1 = 0) (hu : P.μ z.1 ≠ 0) :
    P.J.l z = P.J.g z ∧ P.J.m z ^ 2 ≠ P.J.g z ^ 2 := by
  have h : P.L.cross ^ 2 ≠ P.L.diag ^ 2 := by
    rcases P.L.valid with ⟨hd,hc⟩|⟨hd,hc⟩
    · rw [hd]
      have hn : P.L.cross ≠ -1 := fun h ↦ hc.neg.ne_one (by simp [h])
      intro ht
      have e : (P.L.cross-1)*(P.L.cross+1) = 0 := by linear_combination ht
      exact mul_ne_zero (sub_ne_zero.mpr hc.ne_one)
        (fun h ↦ hn (eq_neg_of_add_eq_zero_left h)) e
    · simp [hd,hc]
  change P.l z.1 = P.g z.1 ∧ P.m z.1 ^ 2 ≠ P.g z.1 ^ 2
  simp only [l,m,g,he,zero_mul,add_zero,mul_pow]
  exact ⟨True.intro,fun e ↦ h (mul_left_cancel₀ (pow_ne_zero 2 hu) e)⟩

end Family

end Layer

end RobustWave
