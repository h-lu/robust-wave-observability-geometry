module

public import Solution.ComplexJetRules

/-! Bounds for every fixed order of the phase and its reciprocal, at varying mass, complex time shift and evaluation point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Lorentz.Repair Aperture
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R}
  {P : Track d (Vec d) W} {e j : ℤ} {c c' : Bool} {m : ℕ}
  {f g : ι → ℝ × Vec d → ℝ} {F G : ι → ℝ × Vec d → ℂ}
local notation "Sm" => ContDiff ℝ ∞

namespace Kernel
open Real
variable {p : Vec d} {T N : ι → ℝ} {M : ℝ}

structure Setup (p : Vec d) (P : Track d (Vec d) W) (M : ℝ) (T N : ι → ℝ) : Prop where
  shift : Poly R T
  mass : Poly R N
  patch : ∀ᶠ i in R.l, Patch p M (T i) (N i) (P.atPt i)

namespace Setup
variable (h : Setup p P M T N)
include h
theorem momentum_jets (u : ℝ × Vec d) :
    CJets P 0 false (fun i ↦ momentum p (T i) u) := by
  have ht := CJets.constant P h.shift
  have hj := CJets.fixed P (F := fun w ↦ ((w.1:ℂ) * Complex.I))
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hg : Sm (fun x : ℝ × Vec d ↦ ⟪x.2-p,u.2⟫) :=
    (contDiff_snd.sub contDiff_const).inner ℝ contDiff_const
  exact ((ht.add hj).mul (CJets.fixed P (contDiff_const (c := (u.1:ℂ)*Complex.I)))).add
    (CJets.fixed P (cx_reg hg))

theorem phase_poly :
    Poly R (sample P (fun i ↦ distC p (T i))) := by
  apply (h.shift.add (Poly.const R (M+M))).mono
  filter_upwards [h.patch] with i hi
  unfold sample
  rw [abs_of_nonneg (norm_nonneg _),Pi.add_apply]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_pos (distC_pos p hi.Tpos _)]
  linarith [hi.re_le,hi.space,imag_le p hi.Tpos (P.atPt i),hi.time,le_abs_self (T i+(M+M))]

theorem phase_unit : UnitAt W 0 (sample P (fun i ↦ distC p (T i))) := by
  rw [UnitAt,normalized_zero]
  constructor
  · exact h.patch.mono fun i hi ↦ norm_ne_zero_iff.mpr (ne p hi.Tpos _)
  · apply Poly.bdd (C := 1)
    filter_upwards [h.patch] with i hi
    have hh := (hi.size.trans hi.shift').trans hi.phase_norm
    simp only [Pi.inv_apply,abs_inv,sample,abs_of_nonneg (norm_nonneg _)]
    exact inv_le_one_of_one_le₀ hh

theorem phase : CJets P 0 false (fun i ↦ distC p (T i)) := by
  have hs := h.patch.mono fun i hi ↦ distC_reg p hi.Tpos
  have hv := Grade.plain h.phase_poly W
  intro m
  induction m with
  | zero => exact CBound.start hs hv
  | succ m ih =>
    refine CBound.grow hs hv fun v ↦ ?_
    apply ((ih.inv h.phase_unit).mul (h.momentum_jets v m)).congr
    exact h.patch.mono fun i hi ↦ (D_distC p hi.Tpos v).symm

theorem phase_inverse : CJets P 0 false (fun i ↦ (distC p (T i))⁻¹) := h.phase.inv h.phase_unit

theorem weights {j : ℤ} {c : Bool}
    (hv : Grade W j c (fun i ↦ envelope p (T i) (N i) (P.atPt i))) :
    Jets P j c (fun i ↦ envelope p (T i) (N i)) := by
  have hh := (var_const P h.mass.neg).mul (h.phase.re.sub (var_const P h.shift))
  apply real_exp hh _ hv
  filter_upwards [h.patch] with i hi
  exact contDiff_const.mul ((Complex.reCLM.contDiff.comp (distC_reg p hi.Tpos)).sub contDiff_const)

theorem lead_bulk (hd : 1 ≤ d) :
    Poly R (fun i ↦ envelope p (T i) (N i) (P.atPt i) *
        ‖lead p (T i) (N i) (P.atPt i)‖⁻¹) := by
  have he := (Poly.const R 2).mul (h.mass.mul (h.shift.add (Poly.const R M)))
  apply ((he.pow d).mul (Poly.const R (exp (-sinh 1))⁻¹)).mono
  filter_upwards [h.patch] with i hi
  have hn := hi.Npos
  have ht := hi.Tpos
  have hl := hi.lead_pos hd
  have hm : 0 < M := zero_lt_one.trans_le hi.size
  have hp := distC_pos p ht (P.atPt i)
  have hu := hi.lead_lower hd
  have hb := pow_le_pow_left₀ (show 0 ≤ 2*(N i*(distC p (T i) (P.atPt i)).re) by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show (distC p (T i) (P.atPt i)).re ≤ T i + M by linarith [hi.re_le,hi.space]) hn.le)
      zero_le_two) d
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  have hw : 0 < envelope p (T i) (N i) (P.atPt i) := exp_pos _
  rw [abs_of_nonneg (mul_nonneg hw.le (inv_nonneg.mpr (norm_nonneg _)))]
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (exp_pos (-sinh 1)).le))
  rw [div_pow,one_pow] at hu
  field_simp at hu ⊢
  linarith only [hu]

end Setup

end Kernel

end StarFront

end RobustWave
