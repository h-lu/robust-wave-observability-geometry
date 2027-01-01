module

public import Solution.ComplexGrades

/-! Smooth exponentials of polynomially controlled complex phases. Values alone determine the exponential weight and whether the result is rapidly decaying. -/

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

namespace CJets
theorem re (hf : CJets P e c F) : Jets P e c (fun i x ↦ (F i x).re) :=
  fun m ↦ (hf m).re

theorem im (hf : CJets P e c F) : Jets P e c (fun i x ↦ (F i x).im) :=
  fun m ↦ (hf m).im

theorem fixed (P : Track d (Vec d) W) {F : ℝ × Vec d → ℂ} (hf : Sm F) :
    CJets P 0 false (fun _ ↦ F) := fun m ↦
  ⟨Bound.fixed P (Kernel.local_flat (Kernel.real_reg hf) _) m,
   Bound.fixed P (Kernel.local_flat (Complex.imCLM.contDiff.comp hf) _) m⟩

theorem real (hf : Jets P e c f) : CJets P e c (fun i ↦ cx (f i)) := by
  intro n
  constructor
  · simp only [cx,Complex.ofReal_re]
    exact hf n
  · simp only [cx,Complex.ofReal_im]
    exact Bound.zero P e c n

theorem constant (P : Track d (Vec d) W) {a : ι → ℝ} (ha : Poly R a) :
    CJets P 0 false (fun i _ ↦ (a i : ℂ)) := real (var_const P ha)

theorem add (hf : CJets P e c F) (hg : CJets P e c G) : CJets P e c (F+G) :=
  fun m ↦ (hf m).add (hg m)
theorem sub (hf : CJets P e c F) (hg : CJets P e c G) : CJets P e c (F-G) :=
  fun m ↦ (hf m).sub (hg m)
theorem neg (hf : CJets P e c F) : CJets P e c (-F) := fun m ↦ (hf m).neg
theorem mul (hf : CJets P e c F) (hg : CJets P j c' G) :
    CJets P (e+j) (c || c') (F*G) := fun m ↦ (hf m).mul (hg m)

theorem inv (hf : CJets P 0 false F) (hu : UnitAt W 0 (sample P F)) :
    CJets P 0 false F⁻¹ := fun m ↦ (hf m).inv hu

theorem congr (hf : CJets P e c F) (he : ∀ᶠ i in R.l, F i = G i) : CJets P e c G :=
  fun m ↦ (hf m).congr he

theorem D (hf : CJets P e c F) (hs : ∀ᶠ i in R.l, Sm (F i)) (v : ℝ × Vec d) :
    CJets P e c (fun i ↦ Aperture.D v (F i)) := by
  intro m
  constructor
  · apply ((hf.re.next v) m).congr
    filter_upwards [hs] with i hi
    exact EventuallyEq.of_eq (Kernel.real_D hi v)
  · apply ((hf.im.next v) m).congr
    filter_upwards [hs] with i hi
    apply EventuallyEq.of_eq
    funext w
    change fderiv ℝ (Complex.imCLM ∘ F i) w v = _
    rw [fderiv_comp _ Complex.imCLM.differentiableAt (hi.differentiable (by simp) w),
      ContinuousLinearMap.fderiv]
    rfl

theorem exp (hf : CJets P 0 false F) (hs : ∀ᶠ i in R.l, Sm (F i))
    (hv : Grade W e c (fun i ↦ Real.exp (F i (P.atPt i)).re)) :
    CJets P e c (fun i ↦ Complex.exp ∘ F i) := by
  have he : ∀ᶠ i in R.l, Sm (Complex.exp ∘ F i) := hs.mono fun i hi ↦
    Complex.contDiff_exp.comp hi
  have hw : Grade W e c (sample P (fun i ↦ Complex.exp ∘ F i)) := by unfold sample; simpa [Complex.norm_exp] using hv
  intro m
  induction m with
  | zero => exact CBound.start he hw
  | succ m ih =>
    apply CBound.grow he hw
    intro v
    have hx := ih.mul ((hf.D hs v) m)
    rw [add_zero,Bool.or_false] at hx
    apply hx.congr
    filter_upwards [hs] with i hi
    funext w
    have hd := (Complex.hasDerivAt_exp _).comp_hasFDerivAt w
      (hi.differentiable (by simp) w).hasFDerivAt
    exact (DFunLike.congr_fun hd.fderiv v).symm
end CJets

theorem real_exp (hf : Jets P 0 false f) (hs : ∀ᶠ i in R.l, Sm (f i))
    (hv : Grade W e c (fun i ↦ Real.exp (f i (P.atPt i)))) :
    Jets P e c (fun i ↦ Real.exp ∘ f i) := by
  have hh := ((CJets.real hf).exp (hs.mono fun i hi ↦ cx_reg hi) hv).re
  simpa only [cx,Function.comp_apply,← Complex.ofReal_exp,Complex.ofReal_re] using! hh

end StarFront

end RobustWave
