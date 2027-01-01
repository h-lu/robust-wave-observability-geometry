module

public import Solution.StarDerivatives

/-! Flat interior instance of the spatial front conditions of Section 5 on an entire interval of levels. Branches are tested individually at ties. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real
variable {d : ℕ} {K O D : Set (Vec d)} {p v w x y : Vec d}
    {a b c q r s t : ℝ}

def Side (g : ℝ × Vec d → ℝ) (z : ℝ × Vec d) : Prop :=
  (∃ v : Vec d, ‖v‖ = 1 ∧ |fderiv ℝ g z (1,0)| < |fderiv ℝ g z (0,v)|) ∧
  ∃ w : Vec d, ‖w‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ Along g z (1,w) 0 r

def graph (m : Vec d → ℝ) (s : ℝ) (z : ℝ × Vec d) := s*z.1 + m z.2

theorem height_side (hd : 2 ≤ d) (hv : ‖v‖ = 1) (hc : 0 < c) (p : Vec d)
    (a : ℝ) (z : ℝ × Vec d) (ht : 1 < c*⟪v,z.2-p⟫) (hs : s = 1 ∨ s = -1) :
    Side (graph (fun x ↦ height a c v (x-p)) s) z := by
  let r := factor c ⟪v,z.2-p⟫
  have hr : r ∈ Ioc (0:ℝ) 1 := factor_mem ht
  have hj (u : ℝ × Vec d) := ((Along.time z u).const_mul s).add (height_along p v z u hc ht a)
  have hs' : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  refine ⟨⟨v,hv,?_⟩,?_⟩
  · unfold graph
    rw [(hj (1,0)).first,(hj (0,v)).first]
    simp only [mul_one,mul_zero,zero_add,axial hv,abs_neg]
    have h₀ : slopeAt v (z.2-p) c (1+r) 0 = 0 := by simp [slopeAt]
    change |s + -slopeAt v (z.2-p) c (1+r) 0| < |1+r|
    rw [h₀,neg_zero,add_zero,hs']
    exact lt_abs.mpr (.inl (by linarith [hr.1]))
  obtain ⟨w,hw,hm,he⟩ := tangent hd hv (z.2-p) hc (show 1 < 1+r by linarith [hr.1])
  have hh := curvature hc hr he
  rcases hs with rfl|rfl
  · refine ⟨w,hw,_,hh,(hj (1,w)).eq ?_ ?_⟩
    · change 1*1 + -slopeAt v (z.2-p) c (1+r) w = 0
      rw [hm]; ring
    · simp only [hw,one_pow,mul_zero,zero_add]
      rfl
  · refine ⟨-w,by simpa,_,hh,(hj (1,-w)).eq ?_ ?_⟩
    · change -1*1 + -slopeAt v (z.2-p) c (1+r) (-w) = 0
      rw [opposite,hm]; ring
    · simp only [norm_neg,hw,one_pow,inner_neg_right,neg_sq,mul_zero,zero_add]
      rfl

structure Front (d : ℕ) (b : ℝ) (D : Set (Vec d)) where
  a : ℝ
  pos : 0 < a
  p : Vec d
  A : Finset (Vec d)
  branches : Vec d → Vec d → ℝ
  regular : ∀ v, ContDiff ℝ ∞ (branches v)
  level : Vec d → ℝ
  continuous : Continuous level
  middle : a < level p
  le : ∀ v ∈ A, ∀ x, branches v x ≤ level x
  max : ∀ x, ∃ v ∈ A, level x = branches v x
  localized : ∀ x, -b-a ≤ level x → x ∈ D
  sides : ∀ v ∈ A, ∀ z : ℝ × Vec d, level z.2 = branches v z.2 → level z.2 ≤ a →
    ∀ s : ℝ, s = 1 ∨ s = -1 → Side (graph (branches v) s) z

theorem front (hd : 2 ≤ d) (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (hO : IsOpen O) (hk : K ⊆ O) (hb : 0 < b) (hr : b ≤ radius K) :
    ∃ D ⊆ O, IsCompact D ∧ Nonempty (Front d b D) := by
  obtain ⟨P,hP⟩ := Fan.exists_fan hK hne hc hO hk hb hr
  have hm (v : Vec d) : ContDiff ℝ ∞ (P.branch v) :=
    (height_smooth P.a P.c v).comp (contDiff_id.sub contDiff_const)
  refine ⟨_,hP,hK.cthickening,⟨P.a,P.pos,P.p,P.A,P.branch,hm,P.level,?_,P.middle,
    fun _ hv x ↦ P.le_level x hv, P.active,fun _ hx ↦ P.localized hc hb hr hx,?_⟩⟩
  · exact Continuous.finset_sup'_apply P.nonempty (fun v _ ↦ (hm v).continuous)
  · intro v hv z he hl s hs
    exact height_side hd (P.valid v hv).1 P.depth P.p P.a z (P.forward_only he hl) hs

end StarFront

end RobustWave
