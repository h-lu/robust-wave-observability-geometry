module

public import Solution.DirectionInterpolation

/-! Quantitative local recovery of all ordinary Cauchy jets, with a uniform power at every positive depth. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
variable {m : ℕ} (P : Model d) (L : Directions d m)


variable {ι : Type*} [Fintype ι] {C : ℝ} {s : ι → Stack d}

theorem matching (hr : Sm r) (hd : d = m+1) (hn : r x ≠ 0)
    (hs : ∀ i, Proper P r x (s i)) (hh : Solves C (fun i ↦ deep P L (s i) x))
    (t : strata P hr x) :
    ∃ c : ι → ℝ, ‖c‖ ≤ C * ‖deepMap P L hr x t‖ ∧
      ∑ i, c i • raw r (s i) x = rawMap P hr x t := by
  let A := Fintype.linearCombination ℝ (fun i ↦ deep P L (s i) x)
  obtain ⟨R,hR⟩ := A.exists_rightInverse_of_surjective
    ((Fintype.range_linearCombination ..).trans hh.covers)
  let B := Fintype.linearCombination ℝ (fun i ↦ (⟨s i,hs i⟩ : strata P hr x))
  let E := B.comp R
  let M := deepMap P L hr x
  let W := rawMap P hr x
  have hm (c) : M (B c) = A c := by
    rw [show B c = _ from Fintype.linearCombination_apply ..,map_sum]
    simp only [map_smul]
    rfl
  have he (a) : M (E a) = a := (hm _).trans (LinearMap.congr_fun hR a)
  obtain ⟨c,hc,ht⟩ := hh (M t)
  refine ⟨c,hc,?_⟩
  have ht' : M (B c) = M t := (hm _).trans ht
  have hy : W (B c) = W t := (recover P L hd hn E he (B c)).symm.trans
    ((congrArg (fun a ↦ W (E a)) ht').trans (recover P L hd hn E he t))
  rw [show B c = _ from Fintype.linearCombination_apply ..,map_sum] at hy
  simp only [map_smul] at hy
  exact hy

theorem comparisons (hr : Sm r) (x : V) :
    ∃ k : ℕ, ∃ U : Fin k → V → Stack d, ∃ J : Fin k → V → Initial d,
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ (∀ i y, Proper P r y (U i y)) ∧
      (∀ i y, raw r (U i y) y = r y ^ 15 • J i y) ∧
      ∀ᶠ y in 𝓝 x, Solves D (fun i ↦ J i y) ∧ ∀ i, ‖deep P L (U i y) y‖ ≤ K := by
  have hs : Covers (id : Initial d → Initial d) := by simp [Covers]
  obtain ⟨k,v,hv⟩ := finite_columns hs
  have h := Directions.standard_free x
  choose f hf he using fun i ↦ h.long (v i).1
  choose g hg ht using fun i ↦ h.short (v i).2
  let J (i) := initial (f i) (g i)
  have hi : (fun i ↦ J i x) = id ∘ v := funext fun i ↦ Prod.ext (he i) (ht i)
  have hj : Continuous (fun y ↦ fun i ↦ J i y) := by
    apply continuous_pi
    intro i
    exact (((standard d).long_cont (Vary.fixed V (hf i) _)).comp
      (continuous_id.prodMk continuous_id)).prodMk (((standard d).short_cont
      (Vary.fixed V (hg i) _)).comp (continuous_id.prodMk continuous_id))
  obtain ⟨D,hD,hd⟩ := Covers.surround (A:=fun i ↦ J i x) (hi.symm ▸ hv)
  choose U hU hu hu' using fun i ↦ compare_stack P L hr (hf i) (hg i)
  let Y (y) := fun i ↦ deep P L (U i y) y
  have hy : Continuous Y := continuous_pi hu
  refine ⟨k,U,J,D,‖Y x‖+1,hD,by positivity,hU,hu',?_⟩
  filter_upwards [hj.continuousAt.eventually hd,
    hy.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one (‖Y x‖)))] with y hh ha
  exact ⟨hh,fun i ↦ (norm_le_pi_norm (Y y) i).trans ha.le⟩


theorem transfer (hr : Sm r) (x : V) (hd : d = m+1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, r y ≠ 0 → ∀ {s : ι → Stack d} {C : ℝ},
      0 ≤ C → (∀ i, Proper P r y (s i)) → Solves C (fun i ↦ deep P L (s i) y) →
      Solves (C * K * (|r y|^15)⁻¹) (fun i ↦ raw r (s i) y) := by
  obtain ⟨k,U,J,D,M,hD,hM,hU,hu,he⟩ := comparisons P L hr x
  refine ⟨1+k*D*M,by positivity,?_⟩
  filter_upwards [he] with y hy hn s C hC hs hh z
  let w := (r y ^ 15)⁻¹ • z
  obtain ⟨a,ha,hw⟩ := hy.1 w
  let u (i) : strata P hr y := ⟨U i y,hU i y⟩
  let t := ∑ i, a i • u i
  obtain ⟨c,hc,ht⟩ := matching P L hr hd hn hs hh t
  refine ⟨c,hc.trans ?_,ht.trans ?_⟩
  · have hb (i) : ‖a i • deepMap P L hr y (u i)‖ ≤ D * ‖w‖ * M := by
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm a i).trans ha) (hy.2 i) (norm_nonneg _) (by positivity)
    unfold t
    rw [map_sum]
    simp only [map_smul]
    have hh' : ‖w‖ = (|r y|^15)⁻¹ * ‖z‖ := by
      rw [show w = _ from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_pow]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC)
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hb i)) hC)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hh']
    have h₀ : 0 ≤ C * (|r y| ^ 15)⁻¹ * ‖z‖ := by positivity
    linarith only [h₀]
  · unfold t
    rw [map_sum]
    have hu' (i) : rawMap P hr y (u i) = r y ^ 15 • J i y := hu i y
    simp only [map_smul,hu']
    simp_rw [smul_comm (a _) (r y^15)]
    rw [←Finset.smul_sum,hw,show w = _ from rfl,smul_inv_smul₀ (pow_ne_zero _ hn)]

end Recovery

end RobustWave
