module

public import Solution.ScalarBox

/-! A real measurable periodic multiplier in the signed range. The clipping inequality holds at zeros as well. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

def clip (A B r : ℝ) := min (A+B) (max (A-B) r)

def select (A B : ℝ) (f : ℝ × Vec d → ℝ) (z : ℝ × Vec d) :=
  clip A B (scalarBox f z / f z)

theorem clip_band (hB : 0 ≤ B) (A r : ℝ) : |clip A B r - A| ≤ B := by
  rw [abs_le,clip]
  constructor
  · have : A-B ≤ min (A+B) (max (A-B) r) := le_min (by linarith) (le_max_left _ _)
    linarith
  · linarith [min_le_left (A+B) (max (A-B) r)]

theorem clip_best {V : ℝ} (hv : |V-A| ≤ B) (r : ℝ) :
    |r-clip A B r| ≤ |r-V| := by
  rw [abs_le] at hv
  unfold clip
  by_cases h : r ≤ A-B
  · rw [max_eq_left h,min_eq_right (by linarith),abs_of_nonpos (by linarith : r-(A-B) ≤ 0),
      abs_of_nonpos (by linarith : r-V ≤ 0)]
    linarith
  rw [max_eq_right (le_of_not_ge h)]
  rcases le_total (A+B) r with he|he
  · rw [min_eq_left he,abs_of_nonneg (by linarith : 0 ≤ r-(A+B)),
      abs_of_nonneg (by linarith : 0 ≤ r-V)]
    linarith
  rw [min_eq_right he,sub_self,abs_zero]
  exact abs_nonneg _

theorem clip_error {V : ℝ} (hv : |V-A| ≤ B) (r s : ℝ) :
    |r - clip A B (r/s)*s| ≤ |r-V*s| := by
  by_cases hs : s = 0
  · simp [hs]
  have h := mul_le_mul_of_nonneg_right (clip_best hv (r/s)) (abs_nonneg s)
  rwa [← abs_mul,← abs_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hs] at h

theorem select_meas (A B : ℝ) (hf : Sm f) : Measurable (select A B f) :=
  measurable_const.min (measurable_const.max
    ((scalar_reg hf).continuous.measurable.div hf.continuous.measurable))

theorem select_period (A B : ℝ) (hf : Sm f) (h : Function.Periodic f (P,0))
    (x : Vec d) : Function.Periodic (fun t ↦ select A B f (t,x)) P := by
  intro t
  have he : (t+P,x) = (t,x)+(P,(0 : Vec d)) := by simp
  simp only [select,he,scalar_period hf h _,h _]

variable {k K : ℝ}

theorem GeoBounds.active_error (hg : GeoBounds d L k K)
    (H : Annulus P A B L M T D p u) (hL : 0 < L) (h : z.2 ∈ active i a L)
    (b : ℝ) :
    ∃ V : ℝ, |V - A| ≤ B+K ∧ |scalarBox (spun i a b L u) z - V*spun i a b L u z| ≤
      K * (Real.exp (-(L/4*T)) * (D*T^2)) := by
  obtain ⟨_,hd,hc⟩ := hg.bound _ (active_range h)
  obtain ⟨V,hv,he⟩ := H.error (unpol (place i a b L z)) h
  let r := radii i a L z.2
  let w := unpol (place i a b L z)
  refine ⟨V+correction d r,?_,?_⟩
  · rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add hv hc)
  rw [H.spun_box hL h,spun_apply]
  have hh : |op r.2 u w - V*u w| ≤ Real.exp (-(L/4*T)) * (D*T^2) := he
  refine le_trans (b := density d r * |op r.2 u w - V*u w|) ?_
    (mul_le_mul hd hh (abs_nonneg _) hg.upper.le)
  rw [← abs_of_pos (density_pos d r),← abs_mul]
  apply le_of_eq
  congr 1
  rw [abs_of_pos (density_pos d r)]
  unfold w r
  ring

theorem GeoBounds.total_error (hg : GeoBounds d L k K)
    (H : Annulus P A B L M T D p u) (hL : 0 < L) (hD : 0 < D) (i : Fin d) (a : Vec d)
    (b : ℝ) {C : ℝ} (hC : B+K ≤ C) (z : ℝ × Vec d) :
    |scalarBox (spun i a b L u) z - select A C (spun i a b L u) z*spun i a b L u z| ≤
      K * (Real.exp (-(L/4*T)) * (D*T^2)) := by
  by_cases h : z.2 ∈ active i a L
  · obtain ⟨V,hv,he⟩ := hg.active_error H hL h b
    exact (clip_error (hv.trans hC) _ _).trans he
  rw [scalar_zero (H.spun_reg hL i a b) (H.spun_zero b h),H.spun_off b h,mul_zero,
    sub_zero,abs_zero]
  have := hg.upper
  positivity

end Layers

end RobustWave
