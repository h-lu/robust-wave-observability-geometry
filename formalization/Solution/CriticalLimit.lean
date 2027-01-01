module

public import Solution.AngularLimits

/-! Eliminate critical limits and all regular limits except the pure ends of the zero-diagonal symbol. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → E} {x : E} {z : ℕ → E} {a b c k l : E → ℝ}
    {A B C D F G L M N T : ℝ}
local notation "Sm" => ContDiff ℝ ∞
namespace Frame
variable {J : Frame E} {h : E → ℝ}
namespace BlowUp
variable (R : BlowUp J h x z k)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem equal_components {a b g m : ℝ} (h : m^2 ≠ g^2) (he : b^2 = a^2)
    (hq : a*(g*a+m*b) + b*(m*a+g*b) = 0) : a = 0 ∧ b = 0 := by
  have h' : (b-a)*(b+a) = 0 := by linear_combination he
  rcases mul_eq_zero.mp h' with hb|hb
  · replace hb := sub_eq_zero.mp hb
    subst b
    have hk : (g+m)*a^2 = 0 := by linear_combination hq / 2
    have hn : g+m ≠ 0 := fun e ↦ h (by linear_combination (m-g)*e)
    have ha := sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hn)
    exact ⟨ha,ha⟩
  · replace hb := eq_neg_of_add_eq_zero_left hb
    subst b
    have hk : (g-m)*a^2 = 0 := by linear_combination hq / 2
    have hn : g-m ≠ 0 := fun e ↦ h (by linear_combination -(m+g)*e)
    have ha := sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hn)
    exact ⟨ha,by simp [ha]⟩

variable (H : Shape J h x C) (hl : J.l x = J.g x) (hm : J.m x ^ 2 ≠ J.g x ^ 2)
  (hcrit : J.w₁ h x = 0 → J.w₂ h x = 0 → δ J.t h x ≠ 0)

include H hcrit in
theorem nontrivial : R.p ≠ 0 ∨ R.q ≠ 0 := by
  by_contra! h
  obtain ⟨hp,hq⟩ := h
  have he : R.e = 1 := by simpa [hp,hq] using R.unit
  have hn := hcrit (by rw [R.first,hp,zero_mul]) (by rw [R.second,hq,zero_mul])
  have hu := (R.equations H).1
  simp [U,he,hp,hq,hn] at hu

include R H hl hm hcrit

theorem vel_ne : R.V ≠ 0 ∨ R.W ≠ 0 := by
  by_contra! h
  obtain ⟨h1,h2⟩ := h
  unfold V at h1
  rw [W,hl] at h2
  have h0 := sub_ne_zero.mpr hm
  have hp : R.p = 0 := by
    apply (mul_eq_zero.mp (show (J.m x^2-J.g x^2)*R.p = 0 by
      linear_combination J.m x*h2 - J.g x*h1)).resolve_left h0
  have hq : R.q = 0 := by
    apply (mul_eq_zero.mp (show (J.m x^2-J.g x^2)*R.q = 0 by
      linear_combination J.m x*h1 - J.g x*h2)).resolve_left h0
  exact (R.nontrivial H hcrit).elim (fun h ↦ h hp) (fun h ↦ h hq)

theorem zero_contribution : C = 0 := by
  by_contra hc
  obtain ⟨e,f,g⟩ := R.equations H
  have hq := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left hc)
  have ht : R.t*R.U = 0 := by rw [U,← mul_assoc,mul_comm R.t,R.eps,zero_mul]
  have hv : R.t^2 * (R.p * R.V^3 + R.q * R.W^3) = 0 := by
    linear_combination R.t^2*R.V^2*e + R.q*R.W*R.t^2*hq - R.t*R.U*R.V^2*ht
  rw [hv,sub_zero,V',W',hl] at g
  have hq' : (-R.V)*(J.g x*(-R.V)+J.m x*R.W)+R.W*(J.m x*(-R.V)+J.g x*R.W) = 0 := by
    apply (mul_eq_zero.mp (show C ^ 2*((-R.V)*(J.g x*(-R.V)+J.m x*R.W)+
      R.W*(J.m x*(-R.V)+J.g x*R.W)) = 0 by linear_combination g/2)).resolve_left
      (pow_ne_zero 2 hc)
  obtain ⟨hi,hj⟩ := equal_components hm (by rw [neg_sq,hq]) hq'
  exact (R.vel_ne H hl hm hcrit).elim (fun h ↦ h (neg_eq_zero.mp hi)) (fun h ↦ h hj)

theorem exceptional (hn : C = 0 → J.w₁ h x ≠ 0 ∨ J.w₂ h x ≠ 0) :
    C = 0 ∧ J.g x = 0 ∧ ((J.w₁ h x ≠ 0 ∧ J.w₂ h x = 0) ∨
      (J.w₁ h x = 0 ∧ J.w₂ h x ≠ 0)) := by
  have hc := R.zero_contribution H hl hm hcrit
  have ht : R.t ≠ 0 := by
    intro ht
    have h := hn hc
    rw [R.first,R.second,ht] at h
    simp at h
  have he := (mul_eq_zero.mp R.eps).resolve_right ht
  obtain ⟨e,_,g⟩ := R.equations H
  have hu : R.U = 0 := by rw [U,he,zero_mul]
  rw [hu,zero_pow (by decide),zero_add] at e
  rw [hc,mul_zero,zero_mul,zero_sub,neg_eq_zero] at g
  replace g := (mul_eq_zero.mp g).resolve_left (pow_ne_zero 2 ht)
  have hne : R.W^2 - R.V^2 ≠ 0 := by
    intro heq
    have hs : R.q^2 = R.p^2 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (J.m x^2 - J.g x^2)*(R.q^2-R.p^2)=0 by
        rw [V,W,hl] at heq
        linear_combination -heq)).resolve_left (sub_ne_zero.mpr hm)
    rw [V,W,hl] at e
    obtain ⟨hp,hq⟩ := equal_components hm hs e
    exact (R.nontrivial H hcrit).elim (fun h ↦ h hp) (fun h ↦ h hq)
  have hp : R.p * R.V = 0 := (mul_eq_zero.mp
    (show R.p*R.V*(R.W^2-R.V^2) = 0 by linear_combination R.W^2*e - g)).resolve_right hne
  have hq : R.q * R.W = 0 := by linear_combination e - hp
  have hv := R.vel_ne H hl hm hcrit
  have hw := R.nontrivial H hcrit
  rw [R.first,R.second]
  refine ⟨hc,?_⟩
  rcases hv with hv|hv
  · have hh := (mul_eq_zero.mp hp).resolve_right hv
    have hn := hw.resolve_left (not_not.mpr hh)
    rw [W,hl,hh,mul_zero,zero_add] at hq
    exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hn)).resolve_right hn,
      Or.inr ⟨by rw [hh,zero_mul],mul_ne_zero hn ht⟩⟩
  · have hh := (mul_eq_zero.mp hq).resolve_right hv
    have hn := hw.resolve_right (not_not.mpr hh)
    rw [V,hh,mul_zero,add_zero] at hp
    exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)).resolve_right hn,
      Or.inl ⟨mul_ne_zero hn ht,by rw [hh,zero_mul]⟩⟩

end BlowUp
end Frame
end Layer

end RobustWave
