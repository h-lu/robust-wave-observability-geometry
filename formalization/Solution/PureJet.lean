module

public import Solution.SelectGradient

/-! At a pure end the scaled small angular derivative is recovered from the first three vanishing conditions and the nonzero first diagonal variation. -/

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
namespace Vanishing
variable (S : Vanishing J h x z)
include S

theorem wave_jet : FlowJet (J.vec h) z J.ε (X (J.vec h) h) 0 0 0 :=
  ⟨S.sw,X_reg S.sw S.sh,S.small₁.down S.scale_ε S.εlim S.pos,
    S.small₂.down S.scale_ε S.εlim S.pos,S.small₃.down S.scale_ε S.εlim S.pos⟩

theorem flat (ha : Sm a) (hi : δ J.i a x = 0) (hj : δ J.j a x = 0)
    (hdi : X (J.vec h) (δ J.i a) x = 0) (hdj : X (J.vec h) (δ J.j a) x = 0) :
    FlowJet (J.vec h) z 1 a (a x) 0 0 := by
  have e := S.radial (a := J.ε) ⟨J.se,J.ei,J.ej⟩
  have h0 := (e.norm S.ez rfl rfl).right (S.jet (J.sv₀ S.sh))
  have T := (((h0.right (S.jet (δ_reg ha J.t))).add
    ((S.jet (J.sv₁ S.sh)).right (S.jet (δ_reg ha J.i)))).add
    ((S.jet (J.sv₂ S.sh)).right (S.jet (δ_reg ha J.j)))).congr (J.X_linear h a)
  refine ⟨S.sw,ha,(S.jet ha).val,T.val.change ?_,T.fst.change ?_⟩
  · simp [hi,hj]
  · simp [hi,hj,hdi,hdj]


theorem pjet (H : Shape J h x 0) (hv : J.v₁ h x = 0) :
    FlowJet (J.vec h) z 1 (J.w₁ h) (J.w₁ h x) 0 0 :=
  S.flat (J.sw₁ S.sh) (H.ii.trans neg_zero) H.ji (by rw [H.dii,hv,mul_zero]) H.dji

theorem qjet (H : Shape J h x 0) (hq : J.w₂ h x = 0) :
    FlowJet (J.vec h) z 1 (J.w₂ h) 0 0 0 :=
  (S.flat (J.sw₂ S.sh) H.ij H.jj H.dij (by rw [H.djj,hq,neg_zero,zero_mul])).norm hq rfl rfl

theorem ujet :
    FlowJet (J.vec h) z J.ε (J.w₀ h) (δ J.t h x) (X (J.vec h) (δ J.t h) x)
      (Y (J.vec h) (δ J.t h) x) :=
  .factor S.sw J.se (J.X_ε h) S.pos (S.jet (δ_reg S.sh J.t))

theorem inert : FlowJet (J.vec h) z J.ε (J.w₀ h * J.v₀ h) 0 0 0 := by
  have v : FlowJet (J.vec h) z 1 (J.v₀ h) 0 0 0 := by
    have hu := (S.radial (a := J.ε) ⟨J.se,J.ei,J.ej⟩).norm S.ez rfl rfl
    have hw : FlowJet (J.vec h) z 1 (J.w₀ h) 0 0 0 := hu.times0
      (S.jet (δ_reg S.sh J.t)) |>.congr (mul_comm _ _)
    simpa only [sub_zero] using! hw.sub ((S.small_scaled S.εlim).times0 (S.jet J.sb))
  simpa only [zero_mul,mul_zero,add_zero] using S.ujet.right v

theorem recover_q (H : Shape J h x 0) (hm : J.m x ≠ 0)
    (hp : J.w₁ h x ≠ 0) (hq : J.w₂ h x = 0) (hv : J.v₁ h x = 0)
    (hg : FlowJet (J.vec h) z J.ε J.g A 0 0) (ha : A ≠ 0) :
    ∃ Q : ℝ, Q ≠ 0 ∧ FlowJet (J.vec h) z J.ε (J.w₂ h) Q 0 0 := by
  have p := S.pjet H hv
  have q := S.qjet H hq
  have e : FlowJet (J.vec h) z 1
      (J.m*J.w₁ h+J.m*J.w₁ h+J.l*J.w₂ h) (J.m x*J.w₁ h x+J.m x*J.w₁ h x) 0 0 := by
    have a := p.lin (S.radial S.rm)
    simpa only [mul_zero,zero_mul,add_zero] using (a.add a).add (q.lin (S.radial S.rl))
  have d : J.m x*J.w₁ h x+J.m x*J.w₁ h x ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hm hp)
  have T : FlowJet (J.vec h) z J.ε
      (J.w₂ h * (J.m*J.w₁ h+J.m*J.w₁ h+J.l*J.w₂ h))
      (-(J.w₁ h x * (J.w₁ h x * A))) 0 0 := by
    have h' := (S.wave_jet.sub S.inert).sub ((hg.lin p).lin p)
    apply (h'.norm (by simp) (by simp) (by simp)).congr
    rw [J.X_wave]
    unfold v₁ v₂ w₁ w₂
    ring
  exact ⟨_,div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hp (mul_ne_zero hp ha))) d,
    FlowJet.recover (J.sw₂ S.sh) e d T⟩

end Vanishing
end Frame
end Layer

end RobustWave
