module

public import Solution.PhaseAlgebra
public import TauCeti.MeasureTheory.Function.Lusin
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Lusin approximation on compact subsets with summable exceptional measures. Exact periodicity on the real slice is enough to descend a function on each fibre. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {P b M θ σ : ℝ} {V U : ℝ × Vec d → ℝ} {K : Set (ℝ × Vec d)}

namespace EntirePeriodic

theorem ae_limit {m : Measure (ℝ × Vec d)} [IsFiniteMeasure m] [m.WeaklyRegular]
    (hp : 0 < P) (hv : ∀ x, Function.Periodic (fun t ↦ V (t,x)) P)
    (hk : IsCompact K) (hm : ∀ᵐ z ∂m, z ∈ K) (h : AEStronglyMeasurable V m) :
    ∃ W : ℕ → ℝ × Vec d → ℝ, (∀ j, EntirePeriodic P (W j)) ∧
      ∀ᵐ z ∂m, Tendsto (fun j ↦ W j z) atTop (𝓝 (V z)) := by
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.top_ne_zero) ℕ
  choose F hF hc hl hu using fun j ↦
    h.exists_isClosed_measure_sdiff_lt_continuousOn hk.measurableSet.nullMeasurableSet
      (measure_ne_top _ _) (hδ j).ne'
  choose W hW hw using fun j ↦ uniform hp hv (hk.of_isClosed_subset (hc j) (hF j)) (hu j)
    (show 0 < 1/((j:ℝ)+1) by positivity)
  have hn : (∑' j, m (K \ F j)) ≠ ⊤ :=
    ((tsum_le_tsum (show (fun j ↦ m (K \ F j)) ≤ δ from fun j ↦ (hl j).le)).trans_lt hs).ne
  refine ⟨W,hW,?_⟩
  filter_upwards [hm,ae_eventually_notMem hn] with z hz he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he,(tendsto_one_div_add_atTop_nhds_zero_nat
    (𝕜 := ℝ)).eventually (gt_mem_nhds hε)] with j hj hj'
  rw [Real.dist_eq]
  exact (hw j z (by_contra fun h' ↦ hj ⟨hz,h'⟩)).trans hj'

def wrap (a c σ : ℝ) (x : ℝ) := σ * (a+c*Real.sin x)
def unwrap (a c σ : ℝ) (x : ℝ) := Real.arcsin ((σ*x-a)/c)

theorem wrap_entire (a c σ : ℝ) (h : EntirePeriodic P V) :
    EntirePeriodic P (fun z ↦ wrap a c σ (V z)) :=
  (const P σ).mul ((const P a).add ((const P c).mul h.sin))

theorem wrap_bounds {L R : ℝ} (h : L < R) (hσ : σ = 1 ∨ σ = -1) (x : ℝ) :
    L ≤ σ*wrap ((L+R)/2) ((R-L)/2) σ x ∧ σ*wrap ((L+R)/2) ((R-L)/2) σ x ≤ R := by
  have he : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
  unfold wrap
  rw [← mul_assoc,he,one_mul]
  constructor <;> nlinarith [Real.neg_one_le_sin x,Real.sin_le_one x]

theorem wrap_limit {L R x : ℝ} (h : L < R) (hσ : σ = 1 ∨ σ = -1)
    (hx : L ≤ σ*x ∧ σ*x ≤ R) :
    wrap ((L+R)/2) ((R-L)/2) σ (unwrap ((L+R)/2) ((R-L)/2) σ x) = x := by
  have hp : 0 < (R-L)/2 := by linarith
  have he : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
  unfold wrap unwrap
  rw [Real.sin_arcsin ((le_div_iff₀ hp).mpr (by linarith [hx.1]))
    ((div_le_iff₀ hp).mpr (by linarith [hx.2])),mul_div_cancel₀ _ hp.ne',
    add_sub_cancel,← mul_assoc,he,one_mul]

end EntirePeriodic

end RobustWave
