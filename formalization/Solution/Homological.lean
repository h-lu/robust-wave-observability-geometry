module

public import Solution.LayerSymbol

/-! Exact solution of a homological equation. The potential is even under simultaneous half turns. The wave corrections are made from mixed modes and obey the odd symmetry. -/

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

namespace Symbol
variable (L : Symbol) (hA : Sm A) (hB : Sm B)

include hA hB in
theorem solve_mode (hf : Synth A B f) (ha : Sm a) (hz : EqOn a 0 K) :
    ∃ h v : Field E, Series K 1 h ∧ Series K 0 v ∧ L.op h + lift a * f = v * lead A B := by
  induction hf generalizing a with
  | mixed p q hp hq he =>
    let b := fun x ↦ -a x / L.value p q
    have hb : Sm b := ha.neg.div_const _
    have hb' : EqOn b 0 K := by intro x hx; simp [b,hz hx]
    have hh : Tag 1 p q := by rw [Int.odd_iff] at he; unfold Tag; omega
    refine ⟨_,0,.term p q hh hb hb',Series.zero K 0,?_⟩
    rw [L.op_atom hb,zero_mul]
    ext x
    simp [atom,lift,b,div_mul_cancel₀ _ (L.mixed_ne hp hq)]
  | prod p q he =>
    have hh : Tag 0 p q := by simpa [Tag,Int.even_iff] using he
    refine ⟨0,_,Series.zero K 1,.term p q hh ha hz,?_⟩
    rw [L.op_zero,atom]
    ring
  | add _ _ hi hj =>
    obtain ⟨h,v,hh,hv,he⟩ := hi ha hz
    obtain ⟨g,u,hg,hu,he'⟩ := hj ha hz
    refine ⟨h+g,v+u,hh.add hg,hv.add hu,?_⟩
    rw [L.op_add hh.reg hg.reg,add_mul,← he,← he']
    ring
  | neg _ hi =>
    obtain ⟨h,v,hh,hv,he⟩ := hi (a := -a) ha.neg
      (fun x hx ↦ by simp only [Pi.neg_apply,hz hx,Pi.zero_apply,neg_zero])
    exact ⟨h,v,hh,hv,by rwa [mul_neg,← neg_mul]⟩
  | left _ hi =>
    obtain ⟨h,v,hh,hv,he⟩ := hi (a := a*A) (ha.mul hA)
      (fun x hx ↦ by simp only [Pi.mul_apply,hz hx,Pi.zero_apply,zero_mul])
    exact ⟨h,v,hh,hv,by rw [← mul_assoc]; exact he⟩
  | right _ hi =>
    obtain ⟨h,v,hh,hv,he⟩ := hi (a := a*B) (ha.mul hB)
      (fun x hx ↦ by simp only [Pi.mul_apply,hz hx,Pi.zero_apply,zero_mul])
    exact ⟨h,v,hh,hv,by rw [← mul_assoc]; exact he⟩

include hA hB in
theorem homological (he : A+B=1) (hf : Series K 1 f) :
    ∃ h v : Field E, Series K 1 h ∧ Series K 0 v ∧ L.op h + f = v * lead A B := by
  induction hf with
  | term p q h ha hz =>
    have ho : Odd (p+q) := by rw [Int.odd_iff]; unfold Tag at h; omega
    exact L.solve_mode hA hB (Synth.odd he p q ho) ha hz
  | add _ _ hi hj =>
    obtain ⟨h,v,hh,hv,he⟩ := hi
    obtain ⟨g,u,hg,hu,he'⟩ := hj
    refine ⟨h+g,v+u,hh.add hg,hv.add hu,?_⟩
    rw [L.op_add hh.reg hg.reg,add_mul,← he,← he']
    ring

end Symbol

end Layer

end RobustWave
