module

public import Solution.CoreNonzero

/-! Control of derivatives of complex Euclidean trial families. The estimates are componentwise over the real spacetime and use the same point value of the weight. -/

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

theorem bound_constant (P : Track d (Vec d) W) {a : ι → ℝ} (ha : Grade W e c a)
    (n : ℕ) : Bound P e c (fun i _ ↦ a i) n := by
  have hs : P.smooth (fun i _ ↦ a i) := Eventually.of_forall fun _ ↦ Local.const _
  cases n with
  | zero => exact ⟨hs,ha⟩
  | succ n =>
    refine Bound.grow hs ha fun v ↦ ?_
    rw [show P.next v (fun i _ ↦ a i) = 0 by funext i; exact dir_const _ _ _]
    exact Bound.zero P e c n

theorem var_const (P : Track d (Vec d) W) {a : ι → ℝ} (ha : Poly R a) :
    Jets P 0 false (fun i _ ↦ a i) := bound_constant P (Grade.plain ha W)

theorem dir_eq (P : Track d (Vec d) W) (v : ℝ × Vec d) (f : ι → ℝ × Vec d → ℝ) :
    P.next v f = fun i ↦ Layer.δ v (f i) := rfl

structure CBound (P : Track d (Vec d) W) (e : ℤ) (c : Bool)
    (F : ι → ℝ × Vec d → ℂ) (m : ℕ) : Prop where
  re : Bound P e c (fun i x ↦ (F i x).re) m
  im : Bound P e c (fun i x ↦ (F i x).im) m

def CJets (P : Track d (Vec d) W) (e : ℤ) (c : Bool) (F : ι → ℝ × Vec d → ℂ) :=
  ∀ m, CBound P e c F m

def sample (P : Track d (Vec d) W) (F : ι → ℝ × Vec d → ℂ) (i : ι) :=
  ‖F i (P.atPt i)‖

namespace CBound

theorem add (hf : CBound P e c F m) (hg : CBound P e c G m) : CBound P e c (F+G) m :=
  ⟨hf.re.add hg.re,hf.im.add hg.im⟩

theorem sub (hf : CBound P e c F m) (hg : CBound P e c G m) : CBound P e c (F-G) m :=
  ⟨hf.re.sub hg.re,hf.im.sub hg.im⟩

theorem neg (hf : CBound P e c F m) : CBound P e c (-F) m := ⟨hf.re.neg,hf.im.neg⟩

theorem mul (hf : CBound P e c F m) (hg : CBound P j c' G m) :
    CBound P (e+j) (c || c') (F*G) m := by
  constructor <;> simp only [Pi.mul_apply,Complex.mul_re,Complex.mul_im]
  · exact (hf.re.mul hg.re).sub (hf.im.mul hg.im)
  · exact (hf.re.mul hg.im).add (hf.im.mul hg.re)

theorem inv (hf : CBound P 0 false F m) (hu : UnitAt W 0 (sample P F)) :
    CBound P 0 false F⁻¹ m := by
  let n := fun i x ↦ Complex.normSq (F i x)
  have hn : Bound P 0 false n m := (hf.re.mul hf.re).add (hf.im.mul hf.im)
  have hi : UnitAt W 0 (P.get n) := by
    rw [show P.get n = (sample P F)^2 by
      ext i; simp [Track.get,n,sample,Complex.normSq_eq_norm_sq]]
    simpa using hu.pow 2
  have hh := hn.inv hi
  constructor
  · simp only [Pi.inv_apply,Complex.inv_re,div_eq_mul_inv]
    exact hf.re.mul hh
  · simp only [Pi.inv_apply,Complex.inv_im,div_eq_mul_inv]
    exact hf.im.neg.mul hh

theorem congr (hf : CBound P e c F m) (he : ∀ᶠ i in R.l, F i = G i) :
    CBound P e c G m := by
  constructor
  · apply hf.re.congr
    filter_upwards [he] with i hi
    simp [hi]
  · apply hf.im.congr
    filter_upwards [he] with i hi
    simp [hi]

theorem forget (hf : CBound P e c F m) : CBound P e false F m :=
  ⟨hf.re.forget,hf.im.forget⟩

theorem start (hs : ∀ᶠ i in R.l, Sm (F i)) (hv : Grade W e c (sample P F)) :
    CBound P e c F 0 := by
  have ctrl (g : ι → ℝ) (hg : ∀ i, |g i| ≤ sample P F i) : Grade W e c g := by
    have hh : ∀ᶠ i in R.l, |normalized W e g i| ≤ |normalized W e (sample P F) i| := by
      apply Eventually.of_forall
      intro i
      simp only [normalized,Pi.div_apply,abs_div]
      exact div_le_div_of_nonneg_right ((hg i).trans (le_abs_self _)) (abs_nonneg _)
    exact ⟨hv.poly.mono hh, fun h ↦ (hv.fast h).mono hh⟩
  exact ⟨⟨hs.mono fun i hi ↦ Kernel.local_flat (Kernel.real_reg hi) _,
    ctrl _ fun _ ↦ Complex.abs_re_le_norm _⟩,
    ⟨hs.mono fun i hi ↦ Kernel.local_flat (Complex.imCLM.contDiff.comp hi) _,
    ctrl _ fun _ ↦ Complex.abs_im_le_norm _⟩⟩

theorem grow (hs : ∀ᶠ i in R.l, Sm (F i)) (hv : Grade W e c (sample P F))
    (hd : ∀ v : ℝ × Vec d, CBound P e c (fun i ↦ D v (F i)) m) :
    CBound P e c F (m+1) := by
  have hh := start hs hv
  constructor
  · refine Bound.grow hh.re.reg hh.re.value fun v ↦ ?_
    apply (hd v).re.congr
    filter_upwards [hs] with i hi
    exact EventuallyEq.of_eq (Kernel.real_D hi v).symm
  · refine Bound.grow hh.im.reg hh.im.value fun v ↦ ?_
    apply (hd v).im.congr
    filter_upwards [hs] with i hi
    apply EventuallyEq.of_eq
    funext w
    change _ = fderiv ℝ (Complex.imCLM ∘ F i) w v
    rw [fderiv_comp _ Complex.imCLM.differentiableAt (hi.differentiable (by simp) w),
      ContinuousLinearMap.fderiv]
    rfl
end CBound

end StarFront

end RobustWave
