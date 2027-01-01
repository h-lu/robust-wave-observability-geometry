module

public import Solution.PureJet

/-! Trace the nonzero small angular derivative one order further. The angular third derivative relation at a pure end forces the same scaled limit to be zero. -/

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

theorem x_remainder (ha : Sm a) (hi : δ J.i a x = 0)
    (hv : FlowJet (J.vec h) z J.ε (J.v₁ h) A 0 0) :
    Scaled z J.ε (X (J.vec h) a - δ J.j a * J.v₂ h) 0 := by
  have t := (S.jet (J.sv₀ S.sh)).val.change S.vzero
  have i := hv.val.right ((S.jet (δ_reg ha J.i)).val.change hi)
  exact (((t.cancel S.pos).right₀ (S.jet (δ_reg ha J.t)).val).add₀
    (i.change (mul_zero _))).cong (by rw [J.X_linear]; ring)

theorem y_remainder (ha : Sm a) (hi : δ J.i a x = 0)
    (hdi : X (J.vec h) (δ J.i a) x = 0)
    (hv : FlowJet (J.vec h) z J.ε (J.v₁ h) A 0 0) :
    Scaled z J.ε (Y (J.vec h) a - X (J.vec h) (δ J.j a * J.v₂ h)) 0 := by
  have v := S.jet (J.sv₀ S.sh)
  have h0 : X (J.vec h) (J.v₀ h) x = 0 := by
    have e : FlowJet (J.vec h) z 1 J.ε 0 0 0 :=
      (S.radial (a := J.ε) ⟨J.se,J.ei,J.ej⟩).norm S.ez rfl rfl
    have f := (e.right (S.jet (δ_reg S.sh J.t))).sub ((S.small_scaled S.εlim).times0 (S.jet J.sb))
    exact v.fst.unique (f.fst.change (by ring))
  have ht := (FlowJet.factor S.sw J.se (J.X_ε h) S.pos v).right (S.jet (δ_reg ha J.t))
  have hh := hv.right (S.jet (δ_reg ha J.i))
  have hc := (ht.add hh).fst.change (B := 0) (by rw [S.vzero,h0,hi,hdi]; ring)
  apply hc.cong
  have hs : Sm (δ J.j a * J.v₂ h) := (δ_reg ha _).mul (J.sv₂ S.sh)
  have h' : Sm (J.ε * J.v₀ h * δ J.t a + J.v₁ h * δ J.i a) :=
    (ht.add hh).reg
  rw [Y,J.X_linear h a,mul_comm (J.v₂ h),X_plus _ h' hs,add_sub_cancel_right]

theorem discard (ha : Sm a) (hi : δ J.i a x = 0)
    (hv : FlowJet (J.vec h) z J.ε (J.v₁ h) A 0 0) (hw : J.v₂ h x ≠ 0)
    (hx : Scaled z J.ε (X (J.vec h) a) 0) : Scaled z J.ε (δ J.j a) 0 := by
  have u := hx.sub₀ (S.x_remainder ha hi hv)
  rw [sub_sub_cancel] at u
  exact (u.divide (S.jet (J.sv₂ S.sh)).val hw).change (zero_div _)

theorem discard₂ (ha : Sm a) (hi : δ J.i a x = 0)
    (hdi : X (J.vec h) (δ J.i a) x = 0) (hij : δ J.i (δ J.j a) x = 0)
    (hv : FlowJet (J.vec h) z J.ε (J.v₁ h) A 0 0) (hw : J.v₂ h x ≠ 0)
    (hx : Scaled z J.ε (X (J.vec h) a) 0) (hy : Scaled z J.ε (Y (J.vec h) a) 0) :
    Scaled z J.ε (δ J.j (δ J.j a)) 0 := by
  have u := hy.sub₀ (S.y_remainder ha hi hdi hv)
  rw [sub_sub_cancel,X_prod _ (δ_reg ha _) (J.sv₂ S.sh)] at u
  have h' := (S.discard ha hi hv hw hx).right₀ (S.jet (J.sv₂ S.sh)).fst
  replace u := u.sub₀ h'
  rw [add_sub_cancel_left,mul_comm] at u
  exact S.discard (δ_reg ha _) hij hv hw ((u.divide (S.jet (J.sv₂ S.sh)).val hw).change
    (zero_div _))

theorem impossible (H : Shape J h x 0) (hm : J.m x ≠ 0)
    (hp : J.w₁ h x ≠ 0) (hq : J.w₂ h x = 0)
    (hg : FlowJet (J.vec h) z J.ε J.g A 0 0) (ha : A ≠ 0)
    (hij : δ J.i (δ J.j (J.w₂ h)) x = 0)
    (hsmall : Scaled z J.ε (δ J.j (δ J.j (J.w₂ h)) + J.w₂ h) 0) :
    False := by
  have hz : J.g x = 0 := (S.radial S.rg).val.unique
    ((hg.val.rescale S.εlim S.pos).change (mul_zero _))
  have hv : J.v₁ h x = 0 := by
    change J.g x*J.w₁ h x + J.m x*J.w₂ h x = _
    rw [hq,hz,zero_mul,mul_zero,add_zero]
  have hw : J.v₂ h x ≠ 0 := by
    change J.m x*J.w₁ h x + J.l x*J.w₂ h x ≠ _
    rw [hq,mul_zero,add_zero]
    exact mul_ne_zero hm hp
  obtain ⟨Q,hQ,hq'⟩ := S.recover_q H hm hp hq hv hg ha
  have v : FlowJet (J.vec h) z J.ε (J.v₁ h) (J.w₁ h x * A + J.m x * Q) 0 0 := by
    have u := hg.lin (S.pjet H hv)
    rw [mul_comm (J.w₁ h) J.g] at u
    have e := u.add (hq'.lin (S.radial S.rm))
    exact e.norm rfl (by ring) (by ring)
  have h₂ := S.discard₂ (J.sw₂ S.sh) H.ij H.dij hij v hw hq'.fst hq'.snd
  exact hQ ((zero_add _).symm.trans ((h₂.add hq'.val).unique hsmall))

end Vanishing
end Frame
end Layer

end RobustWave
