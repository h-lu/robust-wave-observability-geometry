module

public import Solution.RingPlace

/-! The scalar wave operator of the annulus after both radial conjugations. The geometric correction is independent of the frequency parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

theorem spun_inner (hu : Sm v) (h : 0 < radius i (z.2-a)) (b : ℝ) :
    scalarBox (weighted (order d) v ∘ rotate i a b) z =
      power (order d) (radius i (z.2-a)) *
        (plain 1 v (rotate i a b z) +
          order d*(1-order d)/radius i (z.2-a)^2*v (rotate i a b z)) := by
  have h₁ : 0 < (rotate i a b z).1 := h
  rw [rotate_box h (weighted_reg _ h₁ hu.contDiffAt)]
  have he := conjugate (order d) 1 h₁ hu.contDiffAt
  rw [show 2*order d = (d:ℝ)-2 by unfold order; ring] at he
  exact he

theorem Annulus.spun_box (H : Annulus P A B L M T D p u) (hL : 0 < L)
    (h : z.2 ∈ active i a L) (b : ℝ) :
    scalarBox (spun i a b L u) z = density d (radii i a L z.2) *
      (op (radii i a L z.2).2 u (unpol (place i a b L z)) +
       correction d (radii i a L z.2) * u (unpol (place i a b L z))) := by
  have hv := (H.plane_reg hL).comp (move_carries (10*L) er).1
  have hr : 0 < ‖coord (move (10*L) (rotate i a b z))‖ := hL.trans_le h.1
  rw [spun,spun_inner hv (active_pos hL h),move_box (H.plane_reg hL),plane_box H hL hr]
  simp only [Function.comp_apply,plane,weighted_apply,density,correction,place]
  change power (order d) (radii i a L z.2).1 *
    (power (1/2) (radii i a L z.2).2 *
      (op (radii i a L z.2).2 u (unpol (place i a b L z)) +
        (1/2)*(1-1/2)/(radii i a L z.2).2^2 * u (unpol (place i a b L z))) +
      order d*(1-order d)/(radii i a L z.2).1^2 *
        (power (1/2) (radii i a L z.2).2 * u (unpol (place i a b L z)))) = _
  unfold place
  simp only [Function.comp_apply]
  ring

theorem density_pos (d : ℕ) (r : ℝ × ℝ) : 0 < density d r :=
  mul_pos (power_pos _ _) (power_pos _ _)

structure GeoBounds (d : ℕ) (L k K : ℝ) : Prop where
  lower : 0 < k
  upper : 0 < K
  bound : ∀ r ∈ rangePair L,
    k ≤ density d r ∧ density d r ≤ K ∧ |correction d r| ≤ K

theorem geo_bounds (d : ℕ) (hL : 0 < L) : ∃ k K, GeoBounds d L k K := by
  have hc : IsCompact (rangePair L) := isCompact_Icc.prod isCompact_Icc
  have hn : (rangePair L).Nonempty := ⟨(3*L,L),⟨le_rfl,by linarith⟩,le_rfl,by linarith⟩
  have hp (r : ℝ × ℝ) (h : r ∈ rangePair L) : r.1 ≠ 0 ∧ r.2 ≠ 0 :=
    ⟨((show 0 < 3*L by positivity).trans_le h.1.1).ne',(hL.trans_le h.2.1).ne'⟩
  have hd : ContinuousOn (density d) (rangePair L) := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := hp r hr
    apply ContinuousAt.continuousWithinAt
    unfold density power
    fun_prop (disch := assumption)
  have he : ContinuousOn (correction d) (rangePair L) := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := hp r hr
    apply ContinuousAt.continuousWithinAt
    unfold correction
    fun_prop (disch := positivity)
  obtain ⟨r,hr,hm⟩ := hc.exists_isMinOn hn hd
  obtain ⟨S,hS⟩ := hc.exists_bound_of_continuousOn hd
  obtain ⟨U,hU⟩ := hc.exists_bound_of_continuousOn he
  refine ⟨density d r,max 1 (max S U),density_pos _ _,by positivity,fun z hz ↦
    ⟨hm hz,?_,?_⟩⟩
  · exact (le_abs_self _).trans ((hS z hz).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hU z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

end Layers

end RobustWave
