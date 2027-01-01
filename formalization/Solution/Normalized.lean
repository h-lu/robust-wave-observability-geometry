module

public import Solution.OrderTest

/-! Limits of the three gradient components and two angular velocity components after a common normalization. -/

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

structure BlowUp (J : Frame E) (h : E → ℝ) (x : E) (z : ℕ → E) (k : E → ℝ)
    extends Vanishing J h x z where
  e : ℝ
  p : ℝ
  q : ℝ
  t : ℝ
  spos : ∀ n, 0 < k (z n)
  scale : Scaled z 1 k t
  he : Scaled z k J.ε e
  hp : Scaled z k (J.w₁ h) p
  hq : Scaled z k (J.w₂ h) q
  unit : e + |p| + |q| = 1

namespace BlowUp
variable (R : BlowUp J h x z k)

def U := R.e * δ J.t h x
def V := J.g x * R.p + J.m x * R.q
def W := J.m x * R.p + J.l x * R.q

theorem eps : R.e*R.t = 0 := (R.he.rescale R.scale R.spos).unique R.εlim

theorem first : J.w₁ h x = R.p*R.t := (R.jet (J.sw₁ R.sh)).val.unique
  (R.hp.rescale R.scale R.spos)

theorem second : J.w₂ h x = R.q*R.t := (R.jet (J.sw₂ R.sh)).val.unique
  (R.hq.rescale R.scale R.spos)

theorem velocity₁ : J.v₁ h x = R.V*R.t := by
  change J.g x * J.w₁ h x + J.m x * J.w₂ h x = _
  rw [R.first,R.second,V]; ring

theorem velocity₂ : J.v₂ h x = R.W*R.t := by
  change J.m x * J.w₁ h x + J.l x * J.w₂ h x = _
  rw [R.first,R.second,W]; ring

theorem tangency (a : E → ℝ) :
    R.e*X (J.vec h) a x = 0 ∧ R.e*Y (J.vec h) a x = 0 := by
  rcases eq_zero_or_eq_zero_of_mul_eq_zero R.eps with hu|ht
  · simp [hu]
  · have h0 : J.vec h x = 0 := by simp [vec,R.velocity₁,R.velocity₂,R.ez,ht]
    simp [Y,X,δ,h0]

theorem jet₀ : FlowJet (J.vec h) z k (J.w₀ h) R.U 0 0 := by
  have hf := R.jet (δ_reg R.sh J.t)
  have H := FlowJet.factor R.sw J.se (J.X_ε h) R.pos hf
  obtain ⟨h₁,h₂⟩ := R.tangency (δ J.t h)
  exact ⟨R.sw,J.sw₀ R.sh,(H.val.rescale R.he R.pos).change (mul_comm _ _),
    (H.fst.rescale R.he R.pos).change ((mul_comm _ _).trans h₁),
    (H.snd.rescale R.he R.pos).change ((mul_comm _ _).trans h₂)⟩

theorem vel₀ : FlowJet (J.vec h) z k (J.v₀ h) R.U 0 0 := by
  simpa only [sub_zero] using! R.jet₀.sub ((R.small_scaled R.he).times0 (R.jet J.sb))

theorem vel₁ : Scaled z k (J.v₁ h) R.V :=
  (R.hp.left (R.radial R.rg).val).add (R.hq.left (R.radial R.rm).val)

theorem vel₂ : Scaled z k (J.v₂ h) R.W :=
  (R.hp.left (R.radial R.rm).val).add (R.hq.left (R.radial R.rl).val)

theorem tangent_lim (ha : Sm a) :
    Scaled z k (X (J.vec h) a) (R.V * δ J.i a x + R.W * δ J.j a x) := by
  rw [J.X_linear]
  have hu := (R.vel₀.val.left R.εlim).change (zero_mul _)
  have h₀ := hu.right₀ (R.jet (δ_reg ha J.t)).val
  have h₁ := R.vel₁.right (R.jet (δ_reg ha J.i)).val
  have h₂ := R.vel₂.right (R.jet (δ_reg ha J.j)).val
  exact ((h₀.add h₁).add h₂).change (by rw [zero_add])

theorem acceleration (ha : Sm a)
    (hv : Scaled z k (X (J.vec h) (J.v₁ h)) L)
    (hw : Scaled z k (X (J.vec h) (J.v₂ h)) M) :
    Scaled z k (Y (J.vec h) a)
      (R.V * X (J.vec h) (δ J.i a) x + L * δ J.i a x +
       (R.W * X (J.vec h) (δ J.j a) x + M * δ J.j a x)) := by
  have A : Sm (J.ε*J.v₀ h) := J.se.mul (J.sv₀ R.sh)
  have B := J.sv₁ R.sh
  have C := J.sv₂ R.sh
  have d (v : E) := δ_reg ha v
  have h0 : Scaled z k (J.ε*J.v₀ h) 0 := (R.vel₀.val.left R.εlim).change (zero_mul _)
  have h0' : Scaled z k (X (J.vec h) (J.ε*J.v₀ h)) 0 := by
    rw [X_prod _ J.se (J.sv₀ R.sh),J.X_ε,mul_zero,add_zero]
    exact R.vel₀.fst.left₀ R.εlim
  have step {b : E → ℝ} {V V' : ℝ} (s : E) (hb : Sm b) (h₁ : Scaled z k b V)
      (h₂ : Scaled z k (X (J.vec h) b) V') :
      Scaled z k (X (J.vec h) (b*δ s a))
        (V * X (J.vec h) (δ s a) x + V' * δ s a x) := by
    rw [X_prod _ hb (d s)]
    exact ((h₁.right (R.jet (d s)).fst).add (h₂.left (R.jet (d s)).val)).change (by ring)
  change Scaled z k (X (J.vec h) (X (J.vec h) a)) _
  rw [J.X_linear h a]
  have i : Sm (J.ε * J.v₀ h * δ J.t a) := A.mul (d _)
  have j : Sm (J.v₁ h * δ J.i a) := B.mul (d _)
  have r : Sm (J.v₂ h * δ J.j a) := C.mul (d _)
  have ij : Sm (J.ε * J.v₀ h * δ J.t a + J.v₁ h * δ J.i a) := i.add j
  rw [X_plus _ ij r,X_plus _ i j]
  exact (((step J.t A h0 h0').add (step J.i B R.vel₁ hv)).add
    (step J.j C R.vel₂ hw)).change (by ring)

end BlowUp

end Frame
end Layer

end RobustWave
