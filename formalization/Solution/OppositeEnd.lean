module

public import Solution.PureEnd

/-! Exchange the roles of the angular coordinates with their full coefficients and vector field. -/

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

def exchange (J : Frame E) : Frame E :=
  { J with i := J.j, j := J.i, ei := J.ej, ej := J.ei, g := J.l, l := J.g, sg := J.sl, sl := J.sg }

theorem exchange_vec (J : Frame E) (h : E → ℝ) : J.exchange.vec h = J.vec h := by
  ext x
  unfold vec v₀ v₁ v₂
  simp only [exchange,Pi.add_apply,Pi.mul_apply]
  rw [add_comm (J.l x * _),add_comm (J.m x * δ J.j h x),add_right_comm]

theorem Vanishing.exchange (S : Vanishing J h x z) : J.exchange.Vanishing h x z := by
  have e {a : E → ℝ} (h : J.Radial a) : J.exchange.Radial a := ⟨h.1,h.2.2,h.2.1⟩
  refine ⟨S.sh,e S.rl,e S.rm,e S.rg,S.ez,S.pos,S.seq,S.small,?_,?_,?_⟩
  · rw [exchange_vec]; exact S.small₁
  · rw [exchange_vec]; exact S.small₂
  · rw [exchange_vec]; exact S.small₃

theorem Shape.exchange (H : Shape J h x 0) : Shape J.exchange h x 0 := by
  have v : J.exchange.v₁ h = J.v₂ h := add_comm _ _
  have w : J.exchange.v₂ h = J.v₁ h := add_comm _ _
  refine ⟨H.jj.trans neg_zero.symm,H.ij,H.ji,H.ii.trans neg_zero,?_,?_,?_,?_⟩
  · rw [exchange_vec,v]; exact H.djj
  · rw [exchange_vec]; exact H.dij
  · rw [exchange_vec]; exact H.dji
  · rw [exchange_vec,w]; exact H.dii

theorem Vanishing.opposite (S : Vanishing J h x z) (H : Shape J h x 0) (hm : J.m x ≠ 0)
    (hp : J.w₁ h x = 0) (hq : J.w₂ h x ≠ 0)
    (hl : FlowJet (J.vec h) z J.ε J.l A 0 0) (ha : A ≠ 0)
    (hji : δ J.j (δ J.i (J.w₁ h)) x = 0)
    (hsmall : Scaled z J.ε (δ J.i (δ J.i (J.w₁ h)) + J.w₁ h) 0) :
    False := by
  rw [← J.exchange_vec h] at hl
  exact S.exchange.impossible H.exchange hm hq hp hl ha hji hsmall

end Frame
end Layer

end RobustWave
