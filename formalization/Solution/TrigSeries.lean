module

public import Solution.LayerDeriv

/-! Finite cosine sums with smooth parameter dependence, prescribed parity and individual coefficients vanishing at the pure ends. -/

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

def atom (a : E → ℝ) (p q : ℤ) := lift a * mode p q
def Tag (k p q : ℤ) := (p+q-k)%2 = 0

inductive Series (K : Set E) (k : ℤ) : Field E → Prop
  | term (p q : ℤ) {a : E → ℝ} (he : Tag k p q)
      (ha : ContDiff ℝ ∞ a) (hz : EqOn a 0 K) : Series K k (atom a p q)
  | add {f g : Field E} : Series K k f → Series K k g → Series K k (f+g)

variable {l k : ℤ} {R : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem atom_mul (a b : E → ℝ) (p q r s : ℤ) :
    atom a p q * atom b r s =
      atom (fun x ↦ a x * b x / 2) (p-r) (q-s) + atom (fun x ↦ a x * b x / 2) (p+r) (q+s) := by
  have h : (2:Field E)*mode p q*mode r s =
      mode (p-r) (q-s)+mode (p+r) (q+s) := mode_mul _ _ _ _
  ext z
  have he := congrFun h z
  simp only [Pi.mul_apply,Pi.add_apply,Pi.ofNat_apply] at he
  simp only [atom,lift,Pi.mul_apply,Pi.add_apply]
  linarith only [congrArg (fun t ↦ a z.1*b z.1*t) he]

namespace Series

theorem reg (h : Series K k f) : Sm f := by
  induction h with
  | term p q _ ha => exact (lift_reg ha).mul (mode_reg p q)
  | add _ _ hi hj => exact hi.add hj

theorem zero_on (h : Series K k f) {z : Point E} (hz : z.1 ∈ K) : f z = 0 := by
  induction h with
  | term p q _ _ he => simp only [atom,lift,Pi.mul_apply,he hz,Pi.zero_apply,zero_mul]
  | add _ _ hi hj => rw [Pi.add_apply,hi,hj,add_zero]

theorem mono (h : Series K k f) (hs : R ⊆ K) : Series R k f := by
  induction h with
  | term p q he ha hz => exact term _ _ he ha (hz.mono hs)
  | add _ _ hi hj => exact hi.add hj

theorem zero (K : Set E) (k : ℤ) : Series K k 0 := by
  have h := term k 0 (K := K) (k := k) (a := 0) (by simp [Tag]) contDiff_const
    (fun _ _ ↦ rfl)
  simpa only [atom,show lift (0:E → ℝ) = 0 from rfl,zero_mul] using h

theorem neg (h : Series K k f) : Series K k (-f) := by
  induction h with
  | @term p q a he ha hz =>
    rw [show -atom a p q = atom (-a) p q by simp [atom,show lift (-a) = - lift a from rfl]]
    exact .term _ _ he ha.neg (fun x hx ↦ by simp only [Pi.neg_apply,hz hx,Pi.zero_apply,neg_zero])
  | add _ _ hi hj => rw [neg_add]; exact hi.add hj

theorem sub (h : Series K k f) (h' : Series K k g) : Series K k (f-g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem scale (h : Series K k f) (ha : Sm a) : Series K k (lift a*f) := by
  induction h with
  | @term p q b he hb hz =>
    rw [atom,← mul_assoc,show lift a*lift b = lift (a*b) from rfl]
    exact .term _ _ he (ha.mul hb) (fun x hx ↦ by simp only [Pi.mul_apply,hz hx,Pi.zero_apply,mul_zero])
  | add _ _ hi hj => rw [mul_add]; exact hi.add hj

theorem mul (h : Series K k f) (h' : Series R l g) : Series (K ∪ R) (k+l) (f*g) := by
  induction h with
  | add _ _ hi hj => rw [add_mul]; exact hi.add hj
  | @term p q a he ha hz =>
    induction h' with
    | add _ _ hi hj => rw [mul_add]; exact hi.add hj
    | @term r s b he' hb hz' =>
      have hu : Sm (fun x ↦ a x * b x / 2) := (ha.mul hb).div_const _
      have hv : EqOn (fun x ↦ a x * b x / 2) 0 (K ∪ R) := by
        rintro x (hx|hx)
        · simp [hz hx]
        simp [hz' hx]
      unfold Tag at he he'
      rw [atom_mul]
      exact .add (.term _ _ (by unfold Tag; omega) hu hv) (.term _ _ (by unfold Tag; omega) hu hv)

theorem odd_mul (h : Series ∅ 0 f) (h' : Series K 1 g) : Series K 1 (f*g) := by
  simpa only [empty_union,zero_add] using h.mul h'
end Series

end Layer

end RobustWave
