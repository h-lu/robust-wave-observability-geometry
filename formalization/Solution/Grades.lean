module

public import Solution.ScaleCalculus

/-! Weighted scalar estimates. The signed degree is the power of the undifferentiated comparison value. A true flag means decay faster than every power after that normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

variable {ι : Type*} {R : Scale ι} {f g h : ι → ℝ} {e j k : ℤ} {c c' : Bool}

structure Weight (R : Scale ι) where
  val : ι → ℝ
  pos : ∀ᶠ i in R.l, 0 < val i

variable {W : Weight R}

def normalized (W : Weight R) (e : ℤ) (f : ι → ℝ) := f / W.val^e

theorem normalized_mul (W : Weight R) (f g : ι → ℝ) (e j : ℤ) :
    normalized W (e+j) (f*g) =ᶠ[R.l] normalized W e f * normalized W j g := by
  filter_upwards [W.pos] with i hi
  simp only [normalized,Pi.div_apply,Pi.mul_apply,Pi.pow_apply, zpow_add₀ hi.ne',
    div_mul_div_comm]

theorem normalized_add (W : Weight R) (f g : ι → ℝ) (e : ℤ) :
    normalized W e (f+g) = normalized W e f + normalized W e g := by
  ext i
  simp only [normalized,Pi.div_apply,Pi.add_apply,add_div]

theorem normalized_neg (W : Weight R) (f : ι → ℝ) (e : ℤ) :
    normalized W e (-f) = -normalized W e f := by
  simp only [normalized,neg_div]

theorem normalized_inv (W : Weight R) (f : ι → ℝ) (e : ℤ) :
    normalized W (-e) f⁻¹ = (normalized W e f)⁻¹ := by
  simp [normalized,zpow_neg, div_eq_mul_inv, mul_comm]

@[simp] theorem normalized_zero (W : Weight R) (f : ι → ℝ) :
    normalized W 0 f = f := by simp [normalized]

structure Grade (W : Weight R) (e : ℤ) (c : Bool) (f : ι → ℝ) : Prop where
  poly : Poly R (normalized W e f)
  fast : c = true → Rapid R (normalized W e f)

def UnitAt (W : Weight R) (e : ℤ) (f : ι → ℝ) :=
  (∀ᶠ i in R.l, f i ≠ 0) ∧ Poly R (normalized W e f)⁻¹

theorem UnitAt.zero (W : Weight R) {a : ℝ} (ha : a ≠ 0) (hf : Tendsto f R.l (𝓝 a)) :
    UnitAt W 0 f := by
  rw [UnitAt,normalized_zero]
  exact ⟨hf.eventually_ne ha,Poly.lim (hf.inv₀ ha)⟩

namespace Grade

theorem basic (hf : Poly R (normalized W e f)) : Grade W e false f :=
  ⟨hf,fun h ↦ by cases h⟩

theorem quick (hf : Rapid R (normalized W e f)) : Grade W e c f :=
  ⟨hf.poly,fun _ ↦ hf⟩

theorem forget (hf : Grade W e c f) : Grade W e false f := basic hf.poly

theorem plain (hf : Poly R f) (W : Weight R) : Grade W 0 false f :=
  basic (by rwa [normalized_zero])

theorem const (W : Weight R) (a : ℝ) : Grade W 0 false (fun _ ↦ a) := plain (Poly.const R a) W

theorem zero (W : Weight R) (e : ℤ) (c : Bool) : Grade W e c 0 := by
  apply quick
  rw [show normalized W e 0 = 0 by ext; simp [normalized]]
  exact Rapid.zero R

theorem cast (hf : Grade W e c f) (he : e = j) : Grade W j c f := he ▸ hf

theorem congr (hf : Grade W e c f) (he : f =ᶠ[R.l] g) : Grade W e c g := by
  have hn : normalized W e f =ᶠ[R.l] normalized W e g := he.div (EventuallyEq.refl _ _)
  exact ⟨hf.poly.congr hn, fun hc ↦ (hf.fast hc).congr hn⟩

theorem mul (hf : Grade W e c f) (hg : Grade W j c' g) : Grade W (e+j) (c || c') (f*g) := by
  have hh := normalized_mul W f g e j
  refine ⟨(hf.poly.mul hg.poly).congr hh.symm,fun hc ↦ ?_⟩
  rw [Bool.or_eq_true] at hc
  rcases hc with h|h
  · exact ((hf.fast h).mul hg.poly).congr hh.symm
  · exact (hf.poly.mul_rapid (hg.fast h)).congr hh.symm

theorem add (hf : Grade W e c f) (hg : Grade W e c g) : Grade W e c (f+g) := by
  constructor
  · rw [normalized_add]
    exact hf.poly.add hg.poly
  · intro hc
    rw [normalized_add]
    exact (hf.fast hc).add (hg.fast hc)

theorem neg (hf : Grade W e c f) : Grade W e c (-f) := by
  constructor
  · rw [normalized_neg]
    exact hf.poly.neg
  · intro hc
    rw [normalized_neg]
    exact (hf.fast hc).neg

theorem sub (hf : Grade W e c f) (hg : Grade W e c g) : Grade W e c (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem inv (hu : UnitAt W e f) : Grade W (-e) false f⁻¹ :=
  basic (by rw [normalized_inv]; exact hu.2)

theorem sum {α : Type*} {u : α → ι → ℝ} {s : Finset α}
    (h : ∀ a ∈ s, Grade W e c (u a)) : Grade W e c (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero .. 
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun x hx ↦ h x (by simp [hx])))

theorem smul (hf : Grade W e c f) (a : ℝ) : Grade W e c (a • f) := by
  simpa using! (const W a).mul hf

theorem rap (hf : Grade W 0 true f) : Rapid R f := by
  simpa using hf.fast rfl

end Grade

end Lorentz.Repair

end RobustWave
