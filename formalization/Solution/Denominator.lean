module

public import Solution.Expansion
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Differentiation with a variable direction and a controlled denominator on the open set where it is nonzero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞
variable {D F : E → ℝ} {m : ℕ} {w : E → E} {x : E}

def X (w : E → E) (a : E → ℝ) (x : E) : ℝ := δ (w x) a x

theorem X_reg (hw : Sm w) (ha : Sm a) : Sm (X w a) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply hw

theorem X_add (w : E → E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    X w (a+b) x = X w a x + X w b x := by
  simp only [X,δ,fderiv_add ha hb,add_apply]

theorem X_sub (w : E → E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    X w (a-b) x = X w a x - X w b x := by
  simp only [X,δ,fderiv_sub ha hb,sub_apply]

theorem X_mul (w : E → E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    X w (a*b) x = a x * X w b x + b x * X w a x := by
  simp only [X,δ,fderiv_mul ha hb,add_apply,smul_apply,smul_eq_mul]

theorem X_zero_of_eqOn (w : E → E) (ha : EqOn a 0 K) (hK : IsOpen K) :
    EqOn (X w a) 0 K := fun x hx ↦ δ_eqOn_zero ha hK (w x) hx

/-- A smooth numerator valid off the zero set of the given denominator. -/
def Frac (D : E → ℝ) (m : ℕ) (a : E → ℝ) :=
  ∃ b : E → ℝ, Sm b ∧ ∀ x, D x ≠ 0 → a x * D x ^ m = b x

namespace Frac

theorem first (ha : Sm a) (D : E → ℝ) : Frac D 1 (a / D) :=
  ⟨a,ha,fun x hx ↦ by simp [div_mul_cancel₀ _ hx]⟩

theorem regAt (ha : Frac D m a) (hd : Sm D) (hx : D x ≠ 0) : ContDiffAt ℝ ∞ a x := by
  obtain ⟨c,hc,he⟩ := ha
  apply (hc.contDiffAt.div (hd.pow m).contDiffAt (x := x) (pow_ne_zero m hx)).congr_of_eventuallyEq
  exact (hd.continuous.continuousAt.eventually_ne hx).mono fun y hy ↦
    (eq_div_iff (pow_ne_zero m hy)).mpr (he y hy)

theorem diff (ha : Frac D m a) (hd : Sm D) (hx : D x ≠ 0) :
    DifferentiableAt ℝ a x := (ha.regAt hd hx).differentiableAt (by simp)

theorem promote (ha : Frac D m a) (hd : Sm D) : Frac D (m+1) a := by
  obtain ⟨c,hc,he⟩ := ha
  exact ⟨c*D,hc.mul hd,fun x hx ↦ by rw [pow_succ,← mul_assoc,he x hx]; rfl⟩

theorem mul_left (ha : Frac D m a) (hb : Sm b) : Frac D m (b*a) := by
  obtain ⟨c,hc,he⟩ := ha
  exact ⟨b*c,hb.mul hc,fun x hx ↦ by simp only [Pi.mul_apply,mul_assoc,he x hx]⟩

theorem add (ha : Frac D m a) (hb : Frac D m b) : Frac D m (a+b) := by
  obtain ⟨c,hc,he⟩ := ha
  obtain ⟨d,hd,hf⟩ := hb
  exact ⟨c+d,hc.add hd,fun x hx ↦ by simp only [Pi.add_apply,add_mul,he x hx,hf x hx]⟩

theorem sub (ha : Frac D m a) (hb : Frac D m b) : Frac D m (a-b) := by
  obtain ⟨c,hc,he⟩ := ha
  obtain ⟨d,hd,hf⟩ := hb
  exact ⟨c-d,hc.sub hd,fun x hx ↦ by simp only [Pi.sub_apply,sub_mul,he x hx,hf x hx]⟩

theorem dir (ha : Frac D m a) (hd : Sm D) (hw : Sm w) :
    Frac D (m+1) (X w a) := by
  have ha' : ∀ {x}, D x ≠ 0 → DifferentiableAt ℝ a x := fun hx ↦ ha.diff hd hx
  obtain ⟨c,hc,he⟩ := ha
  refine ⟨D*X w c - (fun _ ↦ (m:ℝ))*c*X w D,
    (hd.mul (X_reg hw hc)).sub ((contDiff_const.mul hc).mul (X_reg hw hd)),?_⟩
  intro x hx
  have hf : a * D^m =ᶠ[𝓝 x] c :=
    (hd.continuous.continuousAt.eventually_ne hx).mono fun y hy ↦ he y hy
  have hpow : X w (D^m) x = (m:ℝ) * D x ^ (m-1) * X w D x := by
    simp only [X,δ,fderiv_pow m (hd.differentiable (by simp) x),smul_apply,
      nsmul_eq_mul,smul_eq_mul]
  have hx' : X w c x = X w (a * D^m) x := by simp only [X,δ,hf.fderiv_eq]
  rw [Pi.sub_apply,Pi.mul_apply,hx',X_mul (b := D^m) w (ha' hx) ((hd.pow m).differentiable (by simp) x),
    hpow,Pi.pow_apply,Pi.mul_apply,Pi.mul_apply,← he x hx]
  cases m with
  | zero => simp [mul_comm]
  | succ m => simp only [Nat.add_sub_cancel,pow_succ]; ring

theorem partial_dir (ha : Frac D m a) (hd : Sm D) (v : E) :
    Frac D (m+1) (δ v a) := ha.dir hd (w := fun _ ↦ v) contDiff_const

theorem mul {n : ℕ} (ha : Frac D m a) (hb : Frac D n b) : Frac D (m+n) (a*b) := by
  obtain ⟨c,hc,he⟩ := ha
  obtain ⟨d,hd,hf⟩ := hb
  refine ⟨c*d,hc.mul hd,fun x hx ↦ ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,← he x hx,← hf x hx,pow_add]
  ring

theorem raise {n : ℕ} (ha : Frac D m a) (hd : Sm D) (hm : m ≤ n) : Frac D n a := by
  induction hm with
  | refl => exact ha
  | step _ ih => exact ih.promote hd

theorem compact_bound (ha : Frac D m a) (hK : IsCompact K) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 4*m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ t : ℝ, 0 < t → t ≤ 1 → c*t^4 ≤ D x →
      |t^k * a x| ≤ C := by
  obtain ⟨b,hb,he⟩ := ha
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hb.continuous.continuousOn
  refine ⟨max C 0 / c^m,by positivity,?_⟩
  intro x hx t ht ht' h
  have hd : 0 < D x := lt_of_lt_of_le (by positivity) h
  rw [le_div_iff₀ (by positivity),abs_mul,abs_of_pos (by positivity : 0 < t^k)]
  calc
    t^k * |a x| * c^m = |a x| * (c^m * t^k) := by ring
    _ ≤ |a x| * (c^m * t^(4*m)) := by
      gcongr _ * (_ * ?_)
      exact pow_le_pow_of_le_one ht.le ht' hk
    _ ≤ |a x| * D x^m := by
      rw [pow_mul,← mul_pow]
      gcongr
    _ = ‖b x‖ := by rw [← he x hd.ne',Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hd _)]
    _ ≤ max C 0 := (hC x hx).trans (le_max_left _ _)

end Frac

end Layer

end RobustWave
