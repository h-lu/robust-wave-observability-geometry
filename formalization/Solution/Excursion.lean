module

public import Solution.SecondTest
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! An elementary barrier ruling out positive excursions for a restricted differential inequality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)



variable {F G H : ℝ → ℝ} {a t : ℝ}

theorem local_second (hm : IsLocalMax F a) (hf : ∀ᶠ s in 𝓝 a, HasDerivAt F (G s) s)
    (hg : HasDerivAt G t a) : G a = 0 ∧ t ≤ 0 := by
  have he := hm.hasDerivAt_eq_zero hf.self_of_nhds
  refine ⟨he,?_⟩
  by_contra! ht
  have h₁ : Tendsto (fun s : ℝ ↦ a+s) (𝓝 0) (𝓝 a) := by
    simpa using (continuousAt_const (y:=a)).tendsto.add (tendsto_id (α:=ℝ) (x:=𝓝 0))
  have hd : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s ↦ F (a+s)) (G (a+s)) s :=
    (h₁.eventually hf).mono fun s hs ↦ HasDerivAt.comp_const_add a s hs
  have hu : HasDerivAt (fun s ↦ G (a+s)) t 0 :=
    HasDerivAt.comp_const_add a 0 (by simpa using hg)
  obtain ⟨s,hs,hs'⟩ := ((rises_right hd hu ht (by simp [he])).and
    ((h₁.eventually hm).filter_mono nhdsWithin_le_nhds)).exists
  rw [add_zero] at hs
  exact hs.not_ge hs'

theorem no_excursion (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt F (G s) s)
    (hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt G (H s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, 0 < F s → |G s| ≤ 2 * F s → -F s < H s)
    (h₀ : F 0 ≤ 0) (h₁ : F 1 ≤ 0) : ∀ s ∈ Icc (0:ℝ) 1, F s ≤ 0 := by
  have hD (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 1 ≤ 2 - s^2 := by nlinarith [hs.1,hs.2]
  have hp (s) (hs : s ∈ Icc (0:ℝ) 1) : 0 < 2 - s^2 := one_pos.trans_le (hD _ hs)
  have hc : ContinuousOn (fun s ↦ F s / (2-s^2)) (Icc (0:ℝ) 1) :=
    ContinuousOn.div (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
      (by fun_prop) fun s hs ↦ (hp _ hs).ne'
  obtain ⟨a,ha,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  let M := F a / (2 - a^2)
  have he : F a = M * (2-a^2) := (div_mul_cancel₀ _ (hp a ha).ne').symm
  have hu (s) (hs : s ∈ Icc (0:ℝ) 1) : F s ≤ M * (2-s^2) :=
    (div_le_iff₀ (hp _ hs)).mp (hh hs)
  intro s hs
  by_contra! h
  have hM : 0 < M := pos_of_mul_pos_left (h.trans_le (hu _ hs)) (hp _ hs).le
  have hA : 0 < F a := he.symm ▸ mul_pos hM (hp _ ha)
  have hi : Icc (0:ℝ) 1 ∈ 𝓝 a :=
    Icc_mem_nhds (ha.1.lt_of_ne (fun hz ↦ hA.not_ge (hz ▸ h₀)))
      (ha.2.lt_of_ne (fun hz ↦ hA.not_ge (hz.symm ▸ h₁)))
  have hm : IsLocalMax (fun s ↦ F s + M*s^2) a := by
    apply IsMaxOn.isLocalMax _ hi
    exact isMaxOn_iff.mpr fun s hs ↦ by nlinarith only [hu s hs,he]
  have hd : ∀ᶠ s in 𝓝 a, HasDerivAt (fun s ↦ F s + M*s^2) (G s + (2*M)*s) s := by
    filter_upwards [hi] with t ht
    convert (hf _ ht).fun_add (((hasDerivAt_id' t).pow 2).const_mul M) using 1
    ring
  have hd' : HasDerivAt (fun s ↦ G s + (2*M)*s) (H a + 2*M) a := by
    simpa using (hg _ ha).fun_add ((hasDerivAt_id' a).const_mul (2*M))
  obtain ⟨hG,hH⟩ := local_second hm hd hd'
  have hM' : M ≤ F a := le_trans (le_mul_of_one_le_right hM.le (hD _ ha)) he.ge
  have hG' : |G a| ≤ 2 * F a :=
    abs_le.mpr ⟨by nlinarith [ha.2],by nlinarith [ha.1]⟩
  linarith [hb a ha hA hG',mul_nonneg hM.le (sq_nonneg a)]

end Rays

end RobustWave
