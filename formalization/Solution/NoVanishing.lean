module

public import Solution.LeadZero

/-! No simultaneous vanishing to second order of the four transport iterates at an admissible limiting parameter. -/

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

theorem radial_lift (ha : Sm a) : P.J.Radial (lift a) := by
  refine ⟨lift_reg ha,?_,?_⟩
  · rw [δ_lift ha,show P.J.i.1 = 0 from rfl,δ_zero]
    rfl
  · rw [δ_lift ha,show P.J.j.1 = 0 from rfl,δ_zero]
    rfl

theorem scaled_angular {Z : ℕ → Point E} (S : P.J.Vanishing P.h z Z) (ha : Sm a) :
    FlowJet (P.J.vec P.h) Z (lift P.ε) (lift P.ε * lift a) (a z.1) 0 0 :=
  .factor S.sw P.J.se (P.J.X_ε P.h) S.pos (S.radial (P.radial_lift ha))

theorem no_vanishing {Z : ℕ → Point E} (S : P.J.Vanishing P.h z Z) (hc : P.Cut)
    (hu : P.μ z.1 ≠ 0) (hd : P.L.diag = 0 → P.g₁ z.1 ≠ 0 ∧ P.l₁ z.1 ≠ 0) :
    False := by
  have he : P.ε z.1 = 0 := S.ez
  have H := P.shape he S.hx
  obtain ⟨hl,hm⟩ := P.nonsingular he hu
  obtain ⟨hz,hg,he'⟩ := S.only_pure H hl hm (P.critical hc he S.hx)
    (P.nontrivial he S.hx)
  rw [hz] at H
  have hn : P.J.m z ≠ 0 := fun hm' ↦ hm (by rw [hm',hg])
  have hdiag : P.L.diag = 0 := by
    change P.g z.1 = 0 at hg
    rw [g,he,zero_mul,add_zero] at hg
    exact (mul_eq_zero.mp hg).resolve_left hu
  obtain ⟨ha,hb⟩ := hd hdiag
  obtain ⟨hyx,hxy⟩ := P.third_mixed he
  rcases he' with ⟨hp,hq⟩|⟨hp,hq⟩
  · have h₂ : P.a₂ z = 0 := by simpa [hz] using P.pieces he S.hx
    have hK := hc.edge _ (Or.inr (P.right_zero he h₂ hq))
    have hG : P.J.g = lift P.ε * lift P.g₁ := by
      ext y
      change P.g y.1 = _
      simp [g,hdiag,lift]
    exact S.impossible H hn hp hq ((P.scaled_angular S P.sg₁).congr hG) ha hxy
      (P.endpoints S hK).2
  · have hK := hc.edge _ (Or.inl (P.left_zero he hz hp))
    have hL : P.J.l = lift P.ε * lift P.l₁ := by
      ext y
      change P.l y.1 = _
      simp [l,hdiag,lift]
    exact S.opposite H hn hp hq ((P.scaled_angular S P.sl₁).congr hL) hb hyx
      (P.endpoints S hK).1

end Family

end Layer

end RobustWave
