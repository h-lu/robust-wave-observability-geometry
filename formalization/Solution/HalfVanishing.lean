module

public import Solution.RecoverNormal
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import Solution.PieceSobolev

/-! Zero boundary values on the full half-space for compactly supported continuous representatives and their Sobolev limits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WallSobolev

open Metric Real TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal Distributions Gradient
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "e" => EuclideanSpace.basisFun I ℝ
local notation "H" => upper m
local notation "μ₊" => Measure.restrict (volume : Measure V) H
local notation "H1" => W1p volume H 2
local notation "H₀₁" => W1p0 volume H 2
local notation "Hs" k:max => Wkp volume H 2 k
local notation "value₁" => W1p.value
local notation "reg" => ContDiff ℝ ∞
local notation "Weak" => HasWeakLineDerivOn volume H
variable {k l : ℕ} {K : Set (Vec (m+1))} {f g h : Vec (m+1) → ℝ} {w u : W1p volume (upper m) 2}
  {a : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {i j : (Fin (m+1))} {v : Vec (m+1)}
variable {D : Fin (m+1) → W1p volume (upper m) 2}


theorem mem_of_compact (hh : Continuous f) (hc : HasCompactSupport f)
    (hz : ∀ x : V, x 0 = 0 → f x = 0) (hw : value₁ w =ᵐ[μ₊] f) :
    w ∈ w1p0Submodule volume H 2 := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_ball 0
  let U : Opens V := ⟨ball 0 R,isOpen_ball⟩
  let Ω : Opens V := H ⊓ U
  have hs : Ω ≤ H := inf_le_left
  let z := W1p.restrictL hs w
  have he : value₁ z =ᵐ[volume.restrict Ω] f := (W1p.value_restrictL_ae hs w).trans
    (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hs) le_rfl) hw)
  have h0 : z ∈ w1p0Submodule volume Ω 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (Omega:=Ω) (by norm_num)
      (isBounded_ball.subset fun _ h ↦ h.2) hh.continuousOn ?_ he
    intro x hx
    by_cases hxU : x ∈ U
    · apply hz
      have hn : 0 ≤ x 0 := (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : I) : V →L[ℝ] ℝ).continuous).closure_subset_iff.mpr
        (show (Ω : Set V) ⊆ {x : V | 0 ≤ x 0} from fun y h ↦ (show 0 < y 0 from h.1).le) hx.1
      exact le_antisymm (not_lt.mp fun hp ↦ hx.2 (Ω.isOpen.interior_eq.symm ▸
        (show x ∈ (Ω : Set V) from ⟨hp,hxU⟩))) hn
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hR h)
  refine W1p.mem_w1p0Submodule_of_inter_eq_of_isCompact (U:=U)
    (by change ((H : Set V) ∩ U) ∩ U = (H : Set V) ∩ U; simp)
    hc.isCompact hR h0 ?_ ?_
  · filter_upwards [he] with x hx h
    exact hx.trans (image_eq_zero_of_notMem_tsupport h)
  filter_upwards [hw,ae_restrict_mem (H).isOpen.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 he)] with x hx hy he'
  by_cases h : x ∈ (Ω : Set V)
  · rw [indicator_of_mem h,he' h,hx]
  rw [indicator_of_notMem h,hx]
  exact image_eq_zero_of_notMem_tsupport fun h' ↦ h ⟨hy,hR h'⟩

theorem mem_of_limit (hK : IsCompact K) (hh : Held (value₁ w) K)
    {z : ℕ → H1} (hl : Tendsto z atTop (𝓝 w))
    (hc : ∀ n, ∃ g : V → ℝ, Continuous g ∧ (∀ x : V, x 0 = 0 → g x = 0) ∧
       value₁ (z n) =ᵐ[μ₊] g) : w ∈ w1p0Submodule volume H 2 := by
  obtain ⟨χ,M,hχ,_,he,hc',_,hM,h₁,h₂⟩ := hK.exists_contDiff_cutoff_with_bounds
    isOpen_univ (subset_univ _)
  let T : H1 →L[ℝ] H1 := W1p.contDiffSMulL χ hχ hM (fun x _ ↦ h₁ x) (fun x _ ↦ h₂ x)
  have ht (v : H1) : value₁ (T v) =ᵐ[μ₊] fun x ↦ χ x * value₁ v x := by
    unfold T
    rw [W1p.contDiffSMulL_apply]
    exact W1p.value_contDiffSMul_ae hχ hM (fun x _ ↦ h₁ x) (fun x _ ↦ h₂ x) v
  have hw : T w = w := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [hh,ht w] with x hx he'
    rw [he']
    by_cases h : x ∈ K
    · rw [show χ x = 1 from interior_subset (he h),one_mul]
    rw [hx h,mul_zero]
  have hlim := (T.continuous.tendsto _).comp hl
  rw [hw] at hlim
  apply (w1p0Submodule volume H 2).isClosed.mem_of_tendsto hlim
  filter_upwards with n
  obtain ⟨g,hg,hg0,hgz⟩ := hc n
  exact mem_of_compact (hχ.continuous.mul hg) (HasCompactSupport.mul_right hc')
    (fun x hx ↦ by simp only [Pi.mul_apply,hg0 x hx,mul_zero])
    ((ht (z n)).trans ((EventuallyEq.refl _ χ).mul hgz))

end WallSobolev

end RobustWave
