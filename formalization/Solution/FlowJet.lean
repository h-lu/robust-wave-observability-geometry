module

public import Solution.Scaled

/-! Three limits of a scalar field along a smooth vector field, with one normalization for its value and two derivatives. -/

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

def Y (w : E → E) (a : E → ℝ) := X w (X w a)

theorem Y_reg (hw : Sm w) (ha : Sm a) : Sm (Y w a) := X_reg hw (X_reg hw ha)

theorem X_plus (w : E → E) (ha : Sm a) (hb : Sm b) :
    X w (a+b) = X w a + X w b :=
  funext fun x ↦ X_add w (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)

theorem X_minus (w : E → E) (ha : Sm a) (hb : Sm b) :
    X w (a-b) = X w a - X w b :=
  funext fun x ↦ X_sub w (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)

theorem X_prod (w : E → E) (ha : Sm a) (hb : Sm b) :
    X w (a*b) = a * X w b + b * X w a :=
  funext fun x ↦ X_mul w (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)

theorem Y_prod (hw : Sm w) (ha : Sm a) (hb : Sm b) :
    Y w (a*b) = a * Y w b + X w b * X w a + (b * Y w a + X w a * X w b) := by
  rw [Y,X_prod w ha hb,X_plus (a := a*X w b) (b := b*X w a) w (ha.mul (X_reg hw hb)) (hb.mul (X_reg hw ha)),
    X_prod w ha (X_reg hw hb),X_prod w hb (X_reg hw ha)]
  rfl

structure FlowJet (w : E → E) (z : ℕ → E) (k a : E → ℝ) (A B C : ℝ) : Prop where
  sw : ContDiff ℝ ∞ w
  reg : ContDiff ℝ ∞ a
  val : Scaled z k a A
  fst : Scaled z k (X w a) B
  snd : Scaled z k (Y w a) C

namespace FlowJet

theorem norm (ha : FlowJet w z k a A B C) (h : A = L) (h' : B = M) (h'' : C = N) :
    FlowJet w z k a L M N := h ▸ h' ▸ h'' ▸ ha

theorem plain (hw : Sm w) (hz : Tendsto z atTop (𝓝 x)) (ha : Sm a) :
    FlowJet w z 1 a (a x) (X w a x) (Y w a x) :=
  ⟨hw,ha,.plain hz ha,.plain hz (X_reg hw ha),.plain hz (Y_reg hw ha)⟩

theorem add (ha : FlowJet w z k a A B C) (hb : FlowJet w z k b D F G) :
    FlowJet w z k (a+b) (A+D) (B+F) (C+G) :=
  ⟨ha.sw,ha.reg.add hb.reg,ha.val.add hb.val,
    (ha.fst.add hb.fst).cong (X_plus _ ha.reg hb.reg),
    (ha.snd.add hb.snd).cong (by
      rw [Y,X_plus _ ha.reg hb.reg,X_plus _ (X_reg ha.sw ha.reg) (X_reg ha.sw hb.reg)]; rfl)⟩

theorem sub (ha : FlowJet w z k a A B C) (hb : FlowJet w z k b D F G) :
    FlowJet w z k (a-b) (A-D) (B-F) (C-G) :=
  ⟨ha.sw,ha.reg.sub hb.reg,ha.val.sub hb.val,
    (ha.fst.sub hb.fst).cong (X_minus _ ha.reg hb.reg),
    (ha.snd.sub hb.snd).cong (by
      rw [Y,X_minus _ ha.reg hb.reg,X_minus _ (X_reg ha.sw ha.reg) (X_reg ha.sw hb.reg)]; rfl)⟩

theorem mul (ha : FlowJet w z k a A B C) (hb : FlowJet w z l b D F G) :
    FlowJet w z (k*l) (a*b) (A*D) (A*F+D*B) (A*G+F*B+(D*C+B*F)) := by
  have H := hb.val.mul ha.fst
  have I := hb.fst.mul ha.fst
  have J := hb.val.mul ha.snd
  rw [mul_comm l k] at H I J
  exact ⟨ha.sw,ha.reg.mul hb.reg,ha.val.mul hb.val,
    ((ha.val.mul hb.fst).add H).cong (X_prod _ ha.reg hb.reg),
    (((ha.val.mul hb.snd).add I).add (J.add (ha.fst.mul hb.fst))).cong
      (Y_prod ha.sw ha.reg hb.reg)⟩

theorem left (ha : FlowJet w z k a A B C) (hb : FlowJet w z 1 b D F G) :
    FlowJet w z k (b*a) (D*A) (D*B+A*F) (D*C+B*F+(A*G+F*B)) := by
  simpa only [one_mul] using hb.mul ha

theorem lin (ha : FlowJet w z k a A B C) (hb : FlowJet w z 1 b D 0 0) :
    FlowJet w z k (b*a) (D*A) (D*B) (D*C) := by
  simpa only [mul_zero,zero_mul,add_zero] using ha.left hb

theorem times0 (ha : FlowJet w z k a 0 0 0) (hb : FlowJet w z 1 b D F G) :
    FlowJet w z k (b*a) 0 0 0 := by
  simpa only [mul_zero,zero_mul,add_zero] using ha.left hb

theorem congr (ha : FlowJet w z k a A B C) (h : b = a) :
    FlowJet w z k b A B C := h ▸ ha

theorem right (ha : FlowJet w z k a A B C) (hb : FlowJet w z 1 b D F G) :
    FlowJet w z k (a*b) (A*D) (A*F+D*B) (A*G+F*B+(D*C+B*F)) := by
  simpa only [mul_one] using ha.mul hb

theorem recover (ha : Sm a) (hb : FlowJet w z 1 b D 0 0)
    (hd : D ≠ 0) (hc : FlowJet w z k (a*b) A 0 0) :
    FlowJet w z k a (A/D) 0 0 := by
  have h := hc.val.divide hb.val hd
  have hf : Scaled z k (X w a*b) 0 :=
    (hc.fst.sub₀ ((h.right hb.fst).change (mul_zero _))).cong (by
      rw [X_prod _ ha hb.reg,add_sub_cancel_left,mul_comm])
  have hf' : Scaled z k (X w a) 0 := (hf.divide hb.val hd).change (zero_div D)
  have h₂ : Scaled z k (Y w a*b) 0 :=
    (((hc.snd.sub₀ ((h.right hb.snd).change (mul_zero _))).sub₀
      (hf'.right₀ hb.fst)).sub₀ (hf'.right₀ hb.fst)).cong (by
        rw [Y_prod hc.sw ha hb.reg]; ring)
  exact ⟨hc.sw,ha,h,hf',(h₂.divide hb.val hd).change (zero_div D)⟩

theorem factor (hw : Sm w) (hk : Sm k) (hk' : X w k = 0) (hpos : ∀ n, 0 < k (z n))
    (ha : FlowJet w z 1 a A B C) : FlowJet w z k (k*a) A B C := by
  have hp {b : E → ℝ} (hb : Sm b) : X w (k*b) = k*X w b := by
    rw [X_prod w hk hb,hk',mul_zero,add_zero]
  exact ⟨hw,hk.mul ha.reg,ha.val.cancel hpos,(ha.fst.cancel hpos).cong (hp ha.reg),
    (ha.snd.cancel hpos).cong (by rw [Y,hp ha.reg,hp (X_reg hw ha.reg)]; rfl)⟩

theorem raw (ha : FlowJet w z k a A B C) (hb : FlowJet w z k a D F G) :
    A = D ∧ B = F ∧ C = G := ⟨ha.val.unique hb.val,ha.fst.unique hb.fst,ha.snd.unique hb.snd⟩

end FlowJet

end Layer

end RobustWave
