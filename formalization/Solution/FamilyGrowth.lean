module

public import Solution.WeightedWork
public import Solution.IntegralGrowth

/-! Uniform mode-sum energy estimate. Only finite sums are differentiated. The bound is taken to the full Hilbert norm by the HasSum limit over all finite subsets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {ι : Type*} {b μ s t : ℝ} {κ a : ι → ℝ} {x v f : ι → ℝ → ℝ} {E : ℝ → ℝ}
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)

theorem family_balance
    (h : ∀ i, Oscillator b (κ i) (x i) (v i) (f i))
    (he : ∀ r ∈ J b, HasSum (fun i ↦ modeEnergy μ (a i) (κ i) (x i r) (v i r)) (E r))
    {r u : ℝ} (hr : r ∈ J b) (hu : u ∈ J b) (hru : r ≤ u)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume r u)
    (hq : ∀ᵐ z ∂𝕞, ∀ S : Finset ι,
      |∑ i ∈ S, modeWork μ (a i) (x i z) (v i z) (f i z)| ≤ g z) :
    |E u - E r| ≤ ∫ z in r..u, g z := by
  have hq' := (ae_restrict_iff' measurableSet_Icc).mp hq
  have hlim : Tendsto (fun S : Finset ι ↦
      |∑ i ∈ S, (modeEnergy μ (a i) (κ i) (x i u) (v i u) -
        modeEnergy μ (a i) (κ i) (x i r) (v i r))|) atTop (𝓝 |E u - E r|) :=
    (show Tendsto _ atTop (𝓝 (E u-E r)) from (he u hu).sub (he r hr)).abs
  refine le_of_tendsto hlim (.of_forall fun S ↦ ?_)
  simp_rw [fun i ↦ (h i).balance hr hu μ (a i)]
  rw [← intervalIntegral.integral_finsetSum (f := fun i z ↦
      modeWork μ (a i) (x i z) (v i z) (f i z)) (fun i _ ↦ (h i).work_integrable hr hu μ (a i)),
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hru ?_ hg
  filter_upwards [hq'] with z hz hz'
  have hmem : z ∈ J b := ⟨hr.1.trans hz'.1.le,hz'.2.trans hu.2⟩
  rw [Real.norm_eq_abs]
  exact hz hmem S

theorem family_growth (hμ : 0 < μ) (hk : ∀ i, 1 ≤ κ i)
    (hw : ∀ i, a i ∈ Icc (0:ℝ) 1)
    (h : ∀ i, Oscillator b (κ i) (x i) (v i) (f i))
    (hc : ContinuousOn E (J b))
    (he : ∀ r ∈ J b, HasSum (fun i ↦ modeEnergy μ (a i) (κ i) (x i r) (v i r)) (E r))
    (hq : ∀ᵐ r ∂𝕞, ∃ Q, HasSum (fun i ↦ (μ^2*x i r - f i r)^2) Q ∧ Q ≤ 4*μ^2*E r)
    (hs : s ∈ J b) (ht : t ∈ J b) :
    E t ≤ E s * Real.exp (5*μ*|t-s|) := by
  refine integral_growth hc (by positivity) ?_ hs ht
  intro r hr u hu hru
  have hi := (hc.mono (J_sub hr hu)).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_const_mul]
  refine family_balance h he hr hu hru (hi.const_mul (5*μ)) ?_
  filter_upwards [hq,ae_restrict_mem measurableSet_Icc] with z hz hmem
  obtain ⟨Q,hQ,hb⟩ := hz
  exact weightedWork_sum hμ hk hw (he _ hmem) hQ hb

end RobustWave
