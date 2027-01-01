module

public import Solution.Reparametrize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! First and second directional derivatives of scalar tests. Values are the actual iterated Fréchet derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : A → ℝ} {z v : A} {a b c d : ℝ}

/-- Directional first and second derivatives together with pointwise C² regularity. -/
structure Along (f : A → ℝ) (z v : A) (a b : ℝ) : Prop where
  reg : ContDiffAt ℝ 2 f z
  first : fderiv ℝ f z v = a
  second : fderiv ℝ (fun x ↦ fderiv ℝ f x v) z v = b

namespace Along

theorem eq (hf : Along f z v a b) (ha : a = c) (hb : b = d) : Along f z v c d :=
  ⟨hf.reg,hf.first.trans ha,hf.second.trans hb⟩

theorem const (z v : A) (a : ℝ) : Along (fun _ ↦ a) z v 0 0 := by
  exact ⟨contDiffAt_const,by simp,by simp⟩

theorem linear (f : A →L[ℝ] ℝ) (z v : A) : Along f z v (f v) 0 := by
  exact ⟨f.contDiff.contDiffAt,by simp,by simp⟩

theorem post (hf : Along f z v a b) {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f z)) :
    Along (fun x ↦ φ (f x)) z v (deriv φ (f z) * a)
      (deriv (deriv φ) (f z) * a^2 + deriv φ (f z) * b) :=
  ⟨hφ.comp z hf.reg,by rw [← hf.first]; exact post_deriv hφ hf.reg _,
    by rw [← hf.first,← hf.second]; exact post_second hφ hf.reg _⟩

theorem add (hf : Along f z v a b) (hg : Along g z v c d) :
    Along (fun x ↦ f x + g x) z v (a+c) (b+d) := by
  have he : vary 1 f g = (fun x ↦ f x + g x) := by ext; simp [vary]
  rw [← he]
  refine ⟨vary_regular hf.reg hg.reg _,?_,?_⟩
  · rw [vary_diff (hf.reg.differentiableAt (by norm_num)) (hg.reg.differentiableAt (by norm_num)),
      hf.first,hg.first,one_mul]
  · rw [vary_second hf.reg hg.reg,hf.second,hg.second,one_mul]

theorem const_mul (hf : Along f z v a b) (k : ℝ) :
    Along (fun x ↦ k*f x) z v (k*a) (k*b) := by
  have he : vary k (fun _ ↦ (0:ℝ)) f = (fun x ↦ k * f x) := by ext; simp [vary]
  rw [← he]
  refine ⟨vary_regular contDiffAt_const hf.reg _,?_,?_⟩
  · rw [vary_diff (differentiableAt_const _) (hf.reg.differentiableAt (by norm_num)),hf.first]
    simp
  · rw [vary_second contDiffAt_const hf.reg,hf.second]
    simp

theorem sub (hf : Along f z v a b) (hg : Along g z v c d) :
    Along (fun x ↦ f x - g x) z v (a-c) (b-d) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem mul (hf : Along f z v a b) (hg : Along g z v c d) :
    Along (fun x ↦ f x * g x) z v (a*g z+f z*c) (b*g z+2*a*c+f z*d) := by
  have D {x : A} (h : DifferentiableAt ℝ f x) (k : DifferentiableAt ℝ g x) :
      fderiv ℝ (fun y ↦ f y * g y) x v =
        fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
    rw [(h.hasFDerivAt.fun_mul k.hasFDerivAt).fderiv]
    simp
    ring
  have h1 := hf.reg.differentiableAt (by norm_num)
  have h2 := hg.reg.differentiableAt (by norm_num)
  refine ⟨hf.reg.mul hg.reg,by rw [D h1 h2,hf.first,hg.first],?_⟩
  have he : (fun x ↦ fderiv ℝ (fun y ↦ f y * g y) x v) =ᶠ[𝓝 z]
      (fun x ↦ fderiv ℝ f x v * g x + f x * fderiv ℝ g x v) := by
    filter_upwards [hf.reg.eventually (by simp),hg.reg.eventually (by simp)] with x hx hx'
    exact D (hx.differentiableAt (by norm_num)) (hx'.differentiableAt (by norm_num))
  have hh := ((c2_direction hf.reg v).fun_mul h2.hasFDerivAt).fun_add
    (h1.hasFDerivAt.fun_mul (c2_direction hg.reg v))
  rw [he.fderiv_eq,hh.fderiv]
  have hh1 := (c2_second hf.reg v v).symm.trans hf.second
  have hh2 := (c2_second hg.reg v v).symm.trans hg.second
  simp [ContinuousLinearMap.flip_apply,hh1,hh2,hf.first,hg.first]
  ring

theorem sq (hf : Along f z v a b) :
    Along (fun x ↦ f x ^ 2) z v (2*f z*a) (2*a^2 + 2*f z*b) := by
  simp only [pow_two]
  exact (hf.mul hf).eq (by ring) (by ring)

theorem cosh (hf : Along f z v a b) :
    Along (fun x ↦ Real.cosh (f x)) z v (Real.sinh (f z)*a)
      (Real.cosh (f z)*a^2 + Real.sinh (f z)*b) := by
  simpa using hf.post Real.contDiff_cosh.contDiffAt
theorem sin (hf : Along f z v a b) :
    Along (fun x ↦ Real.sin (f x)) z v (Real.cos (f z)*a)
      (-Real.sin (f z)*a^2 + Real.cos (f z)*b) := by
  simpa using hf.post Real.contDiff_sin.contDiffAt

theorem cos (hf : Along f z v a b) :
    Along (fun x ↦ Real.cos (f x)) z v (-Real.sin (f z)*a)
      (-Real.cos (f z)*a^2 - Real.sin (f z)*b) := by
  simpa [sub_eq_add_neg] using hf.post Real.contDiff_cos.contDiffAt

variable {n : ℕ}

theorem time (z v : ℝ × Vec n) : Along Prod.fst z v v.1 0 :=
  linear (ContinuousLinearMap.fst ℝ ℝ (Vec n)) z v

theorem spatial (l : Vec n →L[ℝ] ℝ) (z v : ℝ × Vec n) :
    Along (fun a ↦ l a.2) z v (l v.2) 0 :=
  linear (l.comp (ContinuousLinearMap.snd ℝ ℝ (Vec n))) z v

theorem dot (x : Vec n) (z v : ℝ × Vec n) :
    Along (fun a ↦ ⟪x,a.2⟫) z v ⟪x,v.2⟫ 0 :=
  spatial (innerSL ℝ x) z v

theorem normSquare (z v : ℝ × Vec n) :
    Along (fun a ↦ ‖a.2‖^2) z v (2*⟪z.2,v.2⟫) (2*‖v.2‖^2) := by
  have he (x : ℝ × Vec n) : fderiv ℝ (fun a : ℝ × Vec n ↦ ‖a.2‖^2) x v = 2*⟪x.2,v.2⟫ := by
    rw [(hasFDerivAt_snd (𝕜 := ℝ) (p := x)).norm_sq.fderiv]
    simp [two_smul,two_mul]
  refine ⟨(ContDiff.norm_sq ℝ contDiff_snd).contDiffAt,he z,?_⟩
  simp only [he]
  rw [(((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).inner ℝ
    (hasFDerivAt_const v.2 z)).const_mul 2).fderiv]
  simp [fderivInnerCLM_apply]

end Along

end RobustWave
