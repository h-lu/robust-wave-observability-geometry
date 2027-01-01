module

public import Solution.EllipseRates

/-! The actual second jets of the ellipse coefficient, obtained by differentiating its defining identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}

namespace Axes
variable {P : Axes}


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p z : Y} {σ : Y → ℝ}

theorem follow_rate (ht : Along σ p z 1 0) {f g v : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ t, HasDerivAt f (g t) t)
    (hv : ∀ t, HasDerivAt g (v t) t) :
    Along (fun x ↦ f (σ x)) p z (g (σ p)) (v (σ p)) := by
  have he : deriv f = g := funext fun _ ↦ (hg _).deriv
  exact (ht.post (φ:=f) (hf.contDiffAt.of_le (by simp))).eq
    (by rw [he,mul_one]) (by simp [he,(hv _).deriv])

theorem Smooth.w_jet (h : P.Smooth) (ht : Along σ p z 1 0) :
    Along (fun x ↦ P.w (σ x)) p z (P.w (σ p)*P.L (σ p)) (P.w (σ p)*P.K^2) :=
  follow_rate ht h.w h.w₁ h.w₂

theorem Smooth.H_jet (h : P.Smooth) (ht : Along σ p z 1 0) :
    Along (fun x ↦ P.H (σ x)) p z (P.g (σ p)) (P.G (σ p)) :=
  follow_rate ht h.H h.H₁ h.H₂

theorem Smooth.f_jet (h : P.Smooth) (ht : Along σ p z 1 0) :
    Along (fun x ↦ P.f (σ x)) p z (P.c (σ p)) (P.D (σ p)) :=
  follow_rate ht h.f h.f₁ h.f₂

theorem Valid.smooth_E (h : P.Valid C s) (hp : P.Smooth) : ContDiffAt ℝ ∞ P.E s :=
  (hp.w.contDiffAt.div hp.H.contDiffAt h.Hpos.ne').pow _

theorem Valid.smooth_Q (h : P.Valid C s) (hp : P.Smooth) : ContDiffAt ℝ ∞ P.Q s :=
  (h.smooth_E hp).div (contDiffAt_const.sub (h.smooth_E hp)) (sub_pos.mpr h.Elt).ne'

theorem jets_eq {f g : Y → ℝ} (hf : Along f p z a b) (hg : Along g p z c d)
    (he : f =ᶠ[𝓝 p] g) : a = c ∧ b = d := by
  have hi : (fun x ↦ fderiv ℝ f x z) =ᶠ[𝓝 p] fun x ↦ fderiv ℝ g x z :=
    he.eventuallyEq_nhds.mono fun _ h ↦ DFunLike.congr_fun h.fderiv_eq _
  rw [←hf.first,←hg.first,he.fderiv_eq,←hf.second,←hg.second,hi.fderiv_eq]
  exact ⟨rfl,rfl⟩

theorem Valid.Q_jet (h : P.Valid C (σ p)) (hp : P.Smooth) (ht : Along σ p z 1 0) :
    Along (fun x ↦ P.Q (σ x)) p z (q₁ (P.H (σ p)) (P.E (σ p)) (P.B (σ p)))
      (q₂ P.K (P.H (σ p)) (P.E (σ p)) (P.B (σ p)) (P.g (σ p)) (P.G (σ p))) := by
  have hw := (hp.w_jet ht).sq
  have hh := (hp.H_jet ht).sq
  have hq := ht.post (φ:=P.Q) ((h.smooth_Q hp).of_le (by simp))
  have he : (fun x ↦ P.Q (σ x) * (P.H (σ x)^2-P.w (σ x)^2)) =ᶠ[𝓝 p]
      fun x ↦ P.w (σ x)^2 := by
    filter_upwards [ht.reg.continuousAt.eventually
      ((hp.H.continuous.continuousAt.eventually (lt_mem_nhds h.Hpos)).and
        ((h.smooth_E hp).continuousAt.eventually (gt_mem_nhds h.Elt)))] with x hx
    exact q_value hx.1 hx.2
  obtain ⟨h₁,h₂⟩ := jets_eq (hq.mul (hh.sub hw)) hw he
  have h₃ := q_first h.Hpos h.Elt h.width (P.g (σ p)) (P.L (σ p))
  have h₄ := q_second h.Hpos h.Elt h.width (P.g (σ p)) (P.G (σ p)) (P.L (σ p)) P.K
  have h₅ := mul_right_cancel₀ h.gap.ne' (add_right_cancel (h₁.trans h₃.symm))
  rw [h₅] at h₂
  exact hq.eq h₅ (mul_right_cancel₀ h.gap.ne'
    (add_right_cancel (add_right_cancel (h₂.trans h₄.symm))))

end Axes

end Profile

end RobustWave
