module

public import Solution.RadialPower
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Smooth passage from the periodic cylinder to the plane. The two angular branches agree on their overlap by integer angular periodicity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


def coord (x : Cyl) : ℂ := ⟨x.1,x.2.1⟩
def pol (x : Cyl) : Cyl := (x.1*cos x.2.1,x.1*sin x.2.1,x.2.2)
def unpol (x : Cyl) : Cyl := (‖coord x‖,(coord x).arg,x.2.2)
def plane (u : Cyl → ℝ) := weighted (1/2) u ∘ unpol

theorem coord_reg : Sm coord := by
  have h₁ : Sm (fun x : Cyl ↦ (x.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h₂ : Sm (fun x : Cyl ↦ (x.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  rw [show coord = (fun x : Cyl ↦ (x.1 : ℂ) + (x.2.1 : ℂ)*Complex.I) from
    funext (fun _ ↦ Complex.mk_eq_add_mul_I _ _)]
  exact h₁.add (h₂.mul contDiff_const)

theorem coord_sq (x : Cyl) : ‖coord x‖^2 = x.1^2+x.2.1^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rfl

theorem pol_norm (hx : 0 < x.1) : ‖coord (pol x)‖ = x.1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) hx.le).mp
  rw [coord_sq]
  simp only [pol,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

theorem pol_unpol (x : Cyl) : pol (unpol x) = x := by
  simp only [pol,unpol,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  rfl

theorem unpol_reg (hx : coord x ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ unpol x := by
  have h : ContDiffAt ℝ ∞ Complex.log (coord x) :=
    (Complex.contDiffAt_log hx).restrict_scalars ℝ
  have he : (fun y : Cyl ↦ (coord y).arg) = Complex.imCLM ∘ Complex.log ∘ coord := by
    ext y
    exact (Complex.log_im _).symm
  have ha : ContDiffAt ℝ ∞ (fun y : Cyl ↦ (coord y).arg) x := by
    rw [he]
    exact Complex.imCLM.contDiff.contDiffAt.comp x (h.comp x coord_reg.contDiffAt)
  exact (coord_reg.contDiffAt.norm ℝ (Complex.mem_slitPlane_iff_arg.mp hx).2).prodMk
    (ha.prodMk (contDiffAt_snd.comp x contDiffAt_snd))

theorem same_angle (hu : Repeats P u) (hx : 0 < x.1) (hy : 0 < y.1)
    (h : pol x = pol y) : weighted (1/2) u x = weighted (1/2) u y := by
  have hr : x.1 = y.1 := (pol_norm hx).symm.trans (by rw [h,pol_norm hy])
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun w : Cyl ↦ w.2.1) h
  simp only [pol,hr,mul_right_inj' hy.ne'] at h₁ h₂
  have h₃ : x.2.2 = y.2.2 := by exact congrArg (fun w : Cyl ↦ w.2.2) (a₁ := pol x) (a₂ := pol y) h
  have he : cos (x.2.1-y.2.1) = 1 := by
    rw [cos_sub,h₁,h₂,← sq,← sq,cos_sq_add_sin_sq]
  obtain ⟨i,hi⟩ := (cos_eq_one_iff _).mp he
  have hx' : x = y + period P i 0 := by
    ext <;> simp [period,hi,hr,h₃]
  rw [weighted_apply,weighted_apply,hr,congrArg u hx',hu i 0 y]

theorem plane_pol (hu : Repeats P u) (hx : 0 < x.1) :
    plane u (pol x) = weighted (1/2) u x :=
  same_angle hu (show 0 < ‖coord (pol x)‖ by rw [pol_norm hx]; exact hx) hx (pol_unpol _)

def flipped (x : Cyl) : Cyl := (-x.1,-x.2.1,x.2.2)
def other (x : Cyl) : Cyl := (x.1,x.2.1+π,x.2.2)

theorem plane_flip (hu : Repeats P u) (hx : coord x ≠ 0) :
    plane u x = weighted (1/2) u (other (unpol (flipped x))) := by
  have he : coord (flipped x) = -coord x := rfl
  apply same_angle hu (norm_pos_iff.mpr hx)
    (show 0 < ‖coord (flipped x)‖ by rw [he,norm_neg]; exact norm_pos_iff.mpr hx)
  rw [pol_unpol]
  simp only [pol,other,unpol,cos_add_pi,sin_add_pi,mul_neg,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,flipped,coord,neg_neg]

theorem plane_reg_away (hu : Repeats P u) (hs : Sm u) (hx : coord x ≠ 0) :
    ContDiffAt ℝ ∞ (plane u) x := by
  by_cases h : coord x ∈ Complex.slitPlane
  · exact (weighted_reg (1/2) (x := unpol x) (norm_pos_iff.mpr hx) hs.contDiffAt).comp x
      (unpol_reg h)
  rw [Complex.mem_slitPlane_iff] at h
  push Not at h
  have hr : (coord x).re < 0 := h.1.lt_of_ne fun he ↦ hx (Complex.ext he h.2)
  have hh : coord (flipped x) = -coord x := rfl
  have hm : coord (flipped x) ∈ Complex.slitPlane := by
    rw [hh,Complex.mem_slitPlane_iff,Complex.neg_re]
    exact Or.inl (neg_pos.mpr hr)
  have hf : Sm flipped := contDiff_fst.neg.prodMk
    ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd))
  have hg : Sm other := contDiff_fst.prodMk
    (((contDiff_fst.comp contDiff_snd).add contDiff_const).prodMk
      (contDiff_snd.comp contDiff_snd))
  have ht := hg.contDiffAt.comp x ((unpol_reg hm).comp x hf.contDiffAt)
  have hw : 0 < (other (unpol (flipped x))).1 :=
    norm_pos_iff.mpr (Complex.mem_slitPlane_iff_arg.mp hm).2
  apply ((weighted_reg (1/2) hw hs.contDiffAt).comp x ht).congr_of_eventuallyEq
  filter_upwards [coord_reg.continuous.continuousAt.eventually_ne hx] with y hy
  exact plane_flip hu hy

theorem Annulus.plane_reg (H : Annulus P A B L₀ M T D p u) (hL : 0 < L₀) : Sm (plane u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : coord x = 0
  · have hh : ‖coord x‖ < L₀ := by rw [hx,norm_zero]; exact hL
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(coord_reg.continuous.norm.tendsto x).eventually (gt_mem_nhds hh)] with y hy
    rw [plane,Function.comp_apply,weighted_apply,H.off (unpol y) (fun h ↦ hy.not_ge h.1.le),
      mul_zero]
  exact plane_reg_away H.repeats H.reg hx

end Layers

end RobustWave
