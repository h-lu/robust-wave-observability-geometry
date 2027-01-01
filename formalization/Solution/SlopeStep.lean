module

public import Solution.SlopeDensity

/-! A rescaled increment between a density sample and the next point in a subdivision. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}


def Remainder (f : E → ℝ) (p : E →L[ℝ] ℝ) (x : E)
    (L : E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ) (a : E) : ℝ :=
  (f (x + t • a) - f x - t * p a) / t^2 - L a a / 2

def Price (L : E →L[ℝ] E →L[ℝ] ℝ) (C : ℝ) (a b : E) (q : E →L[ℝ] ℝ) : ℝ :=
  C * ‖b-a‖^2 + |q (b-a) - (L b b - L a a)/2|

def Touched (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (S : Set E) (C : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y : E, |f y - f x - g x (y-x)| ≤ C * ‖y-x‖^2

theorem step_bound (h : Touched f g S C) {a b : E} {t : ℝ}
    (ht : 0 < t) (ha : x + t • a ∈ S) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    |Remainder f (g x) x L t b - Remainder f (g x) x L t a| ≤
      Price L C a b (t⁻¹ • (g (x+t • a) - g x)) := by
  have hb := h _ ha (x+t • b)
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    map_smul,smul_eq_mul,mul_pow] at hb
  let A := (f (x+t • b)-f (x+t • a)-t*g (x+t • a) (b-a)) / t^2
  have hh : |A| ≤ C*‖b-a‖^2 := by
    unfold A
    rw [abs_div,abs_of_pos (pow_pos ht 2),div_le_iff₀ (by positivity)]
    exact hb.trans_eq (by ring)
  unfold Price
  refine le_trans ?_ (add_le_add_left hh _)
  apply le_trans _ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  simp only [Remainder,A,smul_apply,smul_eq_mul,
    sub_apply,map_sub]
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a b : ι → E} {v w : E}


theorem prices (hd : HasFDerivWithinAt g L S x) (ht : Tendsto t l (𝓝[>] 0))
    (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 w))
    (hs : ∀ᶠ i in l, x + t i • a i ∈ S) :
    Tendsto (fun i ↦ Price L C (a i) (b i) ((t i)⁻¹ • (g (x+t i • a i) - g x))) l
      (𝓝 (Price L C v w (L v))) := by
  have h₀ := (tendsto_nhdsWithin_iff.mp ht).1
  have h₁ : Tendsto (fun i ↦ t i • a i) l (𝓝 0) := by simpa using h₀.smul ha
  have h₂ : Tendsto (fun i ↦ (t i)⁻¹ • t i • a i) l (𝓝 v) := by
    apply ha.congr'
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with i hi
    rw [inv_smul_smul₀ (ne_of_gt (show 0 < t i from hi))]
  have hq := hd.lim h₁ hs h₂
  have hc : Continuous (fun y : E × E × (E →L[ℝ] ℝ) ↦ Price L C y.1 y.2.1 y.2.2) := by
    unfold Price
    fun_prop
  exact (hc.tendsto _).comp (ha.prodMk_nhds (hb.prodMk_nhds hq))

end Sums

end RobustWave
