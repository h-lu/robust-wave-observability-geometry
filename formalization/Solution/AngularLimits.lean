module

public import Solution.Normalized

/-! First and second variations of the normalized gradient at a limiting zero of the sum of the two modes. -/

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

structure Shape (J : Frame E) (h : E → ℝ) (x : E) (C : ℝ) : Prop where
  ii : δ J.i (J.w₁ h) x = -C
  ji : δ J.j (J.w₁ h) x = 0
  ij : δ J.i (J.w₂ h) x = 0
  jj : δ J.j (J.w₂ h) x = C
  dii : X (J.vec h) (δ J.i (J.w₁ h)) x = -(J.w₁ h x) * J.v₁ h x
  dji : X (J.vec h) (δ J.j (J.w₁ h)) x = 0
  dij : X (J.vec h) (δ J.i (J.w₂ h)) x = 0
  djj : X (J.vec h) (δ J.j (J.w₂ h)) x = -(J.w₂ h x) * J.v₂ h x

namespace BlowUp
variable (R : BlowUp J h x z k)

def V' (C : ℝ) := J.g x * (-C * R.V) + J.m x * (C * R.W)
def W' (C : ℝ) := J.m x * (-C * R.V) + J.l x * (C * R.W)
def pp (C : ℝ) := -C * R.V' C - R.t^2 * R.p * R.V^2
def qq (C : ℝ) := C * R.W' C - R.t^2 * R.q * R.W^2

variable (H : Shape J h x C)
include H

theorem diff₁ : Scaled z k (X (J.vec h) (J.w₁ h)) (-C * R.V) :=
  (R.tangent_lim (J.sw₁ R.sh)).change (by rw [H.ii,H.ji]; ring)

theorem diff₂ : Scaled z k (X (J.vec h) (J.w₂ h)) (C * R.W) :=
  (R.tangent_lim (J.sw₂ R.sh)).change (by rw [H.ij,H.jj]; ring)

theorem dv {a b : E → ℝ} (ha : J.Radial a) (hb : J.Radial b) :
    Scaled z k (X (J.vec h) (a * J.w₁ h + b * J.w₂ h))
      (a x * (-C * R.V) + b x * (C * R.W)) := by
  have s : Sm (a * J.w₁ h) := ha.1.mul (J.sw₁ R.sh)
  have t : Sm (b * J.w₂ h) := hb.1.mul (J.sw₂ R.sh)
  rw [X_plus _ s t,X_prod _ ha.1 (J.sw₁ R.sh),X_prod _ hb.1 (J.sw₂ R.sh)]
  exact ((((R.diff₁ H).left (R.radial ha).val).add (R.hp.right (R.radial ha).fst)).add
    (((R.diff₂ H).left (R.radial hb).val).add (R.hq.right (R.radial hb).fst))).change (by ring)

theorem dd {a : E → ℝ} (ha : Sm a) :
    Scaled z k (Y (J.vec h) a)
      (R.V * X (J.vec h) (δ J.i a) x + R.V' C * δ J.i a x +
       (R.W * X (J.vec h) (δ J.j a) x + R.W' C * δ J.j a x)) :=
  R.acceleration ha (R.dv H R.rg R.rm) (R.dv H R.rm R.rl)

theorem jet₁ :
    FlowJet (J.vec h) z k (J.w₁ h) R.p (-C * R.V) (R.pp C) :=
  ⟨R.sw,J.sw₁ R.sh,R.hp,R.diff₁ H,(R.dd H (J.sw₁ R.sh)).change (by
    rw [H.ii,H.ji,H.dii,H.dji,R.first,R.velocity₁,pp]; ring)⟩

theorem jet₂ :
    FlowJet (J.vec h) z k (J.w₂ h) R.q (C * R.W) (R.qq C) :=
  ⟨R.sw,J.sw₂ R.sh,R.hq,R.diff₂ H,(R.dd H (J.sw₂ R.sh)).change (by
    rw [H.ij,H.jj,H.dij,H.djj,R.second,R.velocity₂,qq]; ring)⟩

theorem vjet₁ : FlowJet (J.vec h) z k (J.v₁ h) R.V (R.V' C)
    (J.g x * R.pp C + J.m x * R.qq C) :=
  ((R.jet₁ H).lin (R.radial R.rg)).add ((R.jet₂ H).lin (R.radial R.rm))

theorem vjet₂ : FlowJet (J.vec h) z k (J.v₂ h) R.W (R.W' C)
    (J.m x * R.pp C + J.l x * R.qq C) :=
  ((R.jet₁ H).lin (R.radial R.rm)).add ((R.jet₂ H).lin (R.radial R.rl))

theorem equations : R.U^2 + R.p * R.V + R.q * R.W = 0 ∧
    C * (R.W^2 - R.V^2) = 0 ∧
    2 * C * (R.W * R.W' C - R.V * R.V' C) -
      R.t^2 * (R.p * R.V^3 + R.q * R.W^3) = 0 := by
  have T := (((R.jet₀.mul R.vel₀).add ((R.jet₁ H).mul (R.vjet₁ H))).add
    ((R.jet₂ H).mul (R.vjet₂ H))).congr (J.X_wave h)
  obtain ⟨a,b,c⟩ := T.raw (R.grad_scaled R.he)
  refine ⟨by rw [sq]; exact a,?_,?_⟩
  · simp only [V',W',V,W] at b ⊢
    linear_combination b / 2
  · simp only [pp,qq,V',W',V,W] at c ⊢
    linear_combination c / 2

end BlowUp

end Frame
end Layer

end RobustWave
