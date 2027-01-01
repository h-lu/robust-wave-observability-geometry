module

public import Solution.RowCommutator

/-! Two successive regularized normal rows. Their values at positive depth factor through the ordinary two-jet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Model

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
variable (P : Model d)


def one (a b : V → ℝ) := b - P.op a
def two (a b g : V → ℝ) := P.one b g - P.op (P.one a b)

theorem one_reg (ha : Sm a) (hb : Sm b) : Sm (P.one a b) := less hb (P.op_reg ha)
theorem two_reg (ha : Sm a) (hb : Sm b) (hg : Sm g) : Sm (P.two a b g) :=
  less (P.one_reg hb hg) (P.op_reg (P.one_reg ha hb))

theorem one_germ (hr : Sm r) (ha : Sm a)
    (he : r*b =ᶠ[𝓝 x] P.op (r*a)) : r*P.one a b =ᶠ[𝓝 x] P.corr r a := by
  rw [one,mul_sub]
  rw [P.product hr ha] at he
  exact (he.sub EventuallyEq.rfl).trans (EventuallyEq.of_eq (add_sub_cancel_left ..))

theorem one_zero (hr : Sm r) (ha : Sm a) (hb : Sm b) (hn : r x ≠ 0)
    (he : r*b =ᶠ[𝓝 x] P.op (r*a)) (hz : Zero2 (r*a) x) : Zero1 (P.one a b) x := by
  have h₁ := P.d_corr hr ha (hz.remove ha hr hn)
  have ht := P.one_germ hr ha he
  apply Zero1.remove (r:=r) _ (P.one_reg ha hb) hr hn
  exact ⟨ht.eq_of_nhds.trans h₁.val,fun v ↦ (δ_germ ht v).eq_of_nhds.trans (h₁.first v)⟩

theorem one_val (hr : Sm r) (ha : Sm a) (hn : r x ≠ 0)
    (he : r*b =ᶠ[𝓝 x] P.op (r*a)) (hz : Zero1 (r*a) x) : P.one a b x = 0 := by
  have hs : r x * P.one a b x = 0 :=
    (P.one_germ hr ha he).eq_of_nhds.trans (P.corr_zero (hz.remove ha hr hn) r)
  exact (mul_eq_zero.mp hs).resolve_left hn

theorem two_val (hr : Sm r) (ha : Sm a) (hb : Sm b) (hn : r x ≠ 0)
    (he : r*b =ᶠ[𝓝 x] P.op (r*a)) (hf : r*g =ᶠ[𝓝 x] P.op (r*b))
    (hz : Zero2 (r*a) x) : P.two a b g x = 0 := by
  have hj := P.one_zero hr ha hb hn he hz
  have ht := P.one_germ hr ha he
  have hl : P.corr r b x = P.corr r (P.op a) x := by
    have hh := P.corr_add hr (P.op_reg ha) (P.one_reg ha hb)
    rw [show P.op a + P.one a b = b from add_sub_cancel ..] at hh
    rw [hh,Pi.add_apply,P.corr_zero hj,add_zero]
  have hu : P.op (r*P.one a b) x = r x * P.op (P.one a b) x := by
    rw [P.product hr (P.one_reg ha hb),Pi.add_apply,P.corr_zero hj,add_zero,Pi.mul_apply]
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ hn
  exact (P.one_germ hr hb hf).eq_of_nhds.trans (hl.trans
    ((P.commutes hr ha (hz.remove ha hr hn)).symm.trans ((P.op_germ ht).eq_of_nhds.symm.trans hu)))

end Recovery.Model

end RobustWave
