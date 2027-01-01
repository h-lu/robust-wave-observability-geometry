module

public import Solution.NearRange

/-! Close-time ellipse for an arbitrarily small prescribed localization tolerance and an enlarged output interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}

namespace Axes
variable {P : Axes}


variable {η : ℝ}

theorem near_short (A : ℝ) (hh : height b K r < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s ∈ J b,
      (near b K r A e).H s + |(near b K r A e).f s-s| < η := by
  apply uniform isCompact_Icc
  intro μ hm f s _ _ hs
  have he : Tendsto id μ (𝓝 (0:ℝ)) := tendsto_id.mono_left (hm.trans nhdsWithin_le_nhds)
  have hc : Continuous (fun t ↦ -sinh (A*t)/A) := by fun_prop
  have ht := (near_H_lim b K r A he hs).add
    (((hs.add (he.mul (hc.continuousAt.tendsto.comp hs))).sub hs).abs)
  rw [zero_mul,add_zero,sub_self,abs_zero,add_zero] at ht
  exact ht.eventually (gt_mem_nhds hh)

theorem near_exists (C : ℝ) (hb : 0 < b) (hη : 0 < η) :
    ∃ P : Axes, P.Smooth ∧ P.f 0 = 0 ∧ ∃ a > b, ∀ s ∈ J a, P.NearAt C b η s := by
  obtain ⟨K,hK⟩ := exists_gt (max 1 (2*C))
  have hk : 0 < K := zero_lt_one.trans ((le_max_left _ _).trans_lt hK)
  have hk' : 2*C < K^2 := ((le_max_right _ _).trans_lt hK).trans
    (by nlinarith [(le_max_left _ _).trans_lt hK])
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), height b K r < η ∧ r*K*cosh (K*b) < 1/8 := by
    have hi : Continuous (height b K) := by unfold height; fun_prop
    have hj : Continuous (fun r ↦ r*K*cosh (K*b)) := by fun_prop
    apply mem_nhdsWithin_of_mem_nhds
    exact (hi.continuousAt.eventually (gt_mem_nhds (show height b K 0 < η by simpa [height]))).and
      (hj.continuousAt.eventually (gt_mem_nhds (show (0:ℝ)*K*cosh (K*b) < 1/8 by norm_num)))
  obtain ⟨r,hbase,⟨hr₀,hr'⟩,hr⟩ := ((near_base b hk').and (h₁.and self_mem_nhdsWithin)).exists
  obtain ⟨A,ha,hA⟩ := ((near_ready hr hbase).and (eventually_gt_atTop (0:ℝ))).exists
  have h₂ : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e*cosh (A*b) < 1/8 := by
    have hi : Continuous (fun e ↦ e*cosh (A*b)) := by fun_prop
    exact (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
      ((hi.continuousAt.eventually (gt_mem_nhds (show (0:ℝ)*cosh (A*b) < 1/8 by norm_num))).filter_mono
        nhdsWithin_le_nhds)
  obtain ⟨e,⟨he,he'⟩,hstrong,hwidth,hshort⟩ := (h₂.and ((near_strong hr hbase ha).and
    ((near_narrow hb hk hr hA).and (near_short A hr₀)))).exists
  refine ⟨near b K r A e,near_smooth _ _ _ _ hA,by simp [near],extend_J hb.le ?_⟩
  intro s hs
  exact near_open ⟨⟨mul_pos hr (cosh_pos _),hwidth s hs,hstrong s hs⟩,
    near_inside hb hk hr hA he hr' he' hs,hshort s hs⟩

end Axes

end Profile

end RobustWave
