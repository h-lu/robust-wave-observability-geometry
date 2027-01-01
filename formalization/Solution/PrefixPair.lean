module

public import Solution.PrefixLimits

/-! Wall pairing on closed prefixes and continuity on the entire time–boundary space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {b t : ℝ} {n : ℕ} {φ : X → Vec n} {w v : ℝ × X → Vec n}

def prefixPair (μ : Measure X) (b t : ℝ) (w : ℝ × X → Vec n) (φ : X → Vec n) :=
  ∫ z in Icc (-b) t ×ˢ univ, ⟪w z,φ z.2⟫ ∂((volume : Measure ℝ).prod μ)

theorem prefixPair_congr (ht : t ∈ J b) (h : w =ᵐ[slab μ b] v) :
    prefixPair μ b t w φ = prefixPair μ b t v φ := by
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono (prefix_le_slab μ ht))] with z hz
  rw [hz]

theorem prefixPair_cont (ht : t ∈ J b) (h : MemLp (φ ∘ Prod.snd) 2 (slab μ b)) :
    Continuous (fun g : Lp (Vec n) 2 (slab μ b) ↦ prefixPair μ b t g φ) := by
  let S : Set (ℝ × X) := Icc (-b) t ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hm := h.indicator hS.nullMeasurableSet
  let a := hm.toLp _
  have he (g : Lp (Vec n) 2 (slab μ b)) :
      prefixPair μ b t g φ = ⟪g,a⟫ := by
    rw [← pair_L2 (Filter.EventuallyEq.refl _ _) hm.coeFn_toLp.symm]
    have hi : (fun z ↦ ⟪g z,S.indicator (φ ∘ Prod.snd) z⟫) =
        S.indicator (fun z ↦ ⟪g z,φ z.2⟫) := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    have hμ : (slab μ b).restrict S = ((volume : Measure ℝ).prod μ).restrict S := by
      rw [slab_eq,Measure.restrict_restrict_of_subset
        (show S ⊆ J b ×ˢ univ from prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl)]
    rw [hi, integral_indicator hS,hμ]
    rfl
  exact (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := a))).congr (fun g ↦ (he g).symm)

end RobustWave
