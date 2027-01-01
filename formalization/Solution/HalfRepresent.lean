module

public import Solution.HalfSupremum

/-! Continuous representatives of high-order states, with the same pointwise estimate on the closed half-space. -/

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

variable {U Z : Wkp volume (upper m) 2 k} {x : Vec (m+1)} {C : ℝ}
local notation "D₊" => closedHalf m


structure Rep (U : Hs k) (f : V → ℝ) : Prop where
  cont : ContinuousOn f D₊
  eq : Wkp.value k U =ᵐ[μ₊] f

theorem sub_closed : (H : Set V) ⊆ D₊ := fun x hx ↦ (show 0 < x 0 from hx).le

theorem Rep.unique (hf : Rep U f) (hg : Rep U g) : EqOn f g D₊ := by
  have he := Measure.eqOn_open_of_ae_eq (hf.eq.symm.trans hg.eq) (H).isOpen
    (hf.cont.mono sub_closed) (hg.cont.mono sub_closed)
  intro x hx
  have : (𝓝[(H : Set V)] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [cl_half])
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf.cont x hx).mono sub_closed) ((hg.cont x hx).mono sub_closed)
    (by filter_upwards [self_mem_nhdsWithin] with _ hy using he hy)

theorem Rep.sub (hf : Rep U f) (hg : Rep Z g) : Rep (U-Z) (f-g) := by
  refine ⟨hf.cont.sub hg.cont,?_⟩
  rw [Wkp.value_sub]
  exact (Lp.coeFn_sub ..).trans (hf.eq.sub hg.eq)

theorem Checks.limit (hc : Checks m k C) {u : ℕ → Hs k} {f : ℕ → V → ℝ}
    (ht : Tendsto u atTop (𝓝 U)) (hf : ∀ j, reg (f j))
    (he : ∀ j, Wkp.value k (u j) =ᵐ[μ₊] f j) :
    ∃ g, Rep U g ∧ TendstoUniformlyOn f g atTop D₊ ∧
      ∀ x ∈ D₊, ‖g x‖ ≤ C * ‖U‖ := by
  have hr (j : ℕ) : Rep (u j) (f j) := ⟨(hf j).continuous.continuousOn,he j⟩
  have hC := hc.1
  have hu : UniformCauchySeqOn f atTop D₊ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/(C+1)) (by positivity)
    refine ⟨N,fun a ha b hb x hx ↦ ?_⟩
    have h := hc.2 (u a - u b) (f a-f b) (((hf a).sub (hf b)).of_le (by simp))
      ((hr a).sub (hr b)).eq x hx
    rw [dist_eq_norm]
    apply lt_of_le_of_lt h
    rw [←dist_eq_norm,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show C ≤ C+1 by simp) dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < C+1)).mp
        (hN a ha b hb))
  let g := fun x ↦ limUnder atTop (fun j ↦ f j x)
  have hg : TendstoUniformlyOn f g atTop D₊ :=
    hu.tendstoUniformlyOn_of_tendsto fun x hx ↦ (hu.cauchySeq hx).tendsto_limUnder
  refine ⟨g,⟨hg.continuousOn (.of_forall fun j ↦ (hr j).cont),?_⟩,hg,fun x hx ↦ ?_⟩
  · have hval := ((Wkp.valueL k).continuous.tendsto U).comp ht
    simp only [Function.comp_def,Wkp.valueL_apply] at hval
    obtain ⟨s,hs,hsl⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
    filter_upwards [hsl,ae_all_iff.mpr he,ae_restrict_mem (H).isOpen.measurableSet] with x h h' hx
    exact tendsto_nhds_unique_of_eventuallyEq h
      ((hg.tendsto_at (sub_closed hx)).comp hs.tendsto_atTop) (.of_forall fun j ↦ h' (s j))
  exact le_of_tendsto_of_tendsto (hg.tendsto_at hx).norm (ht.norm.const_mul C)
    (.of_forall fun j ↦ hc.2 _ _ ((hf j).of_le (by simp)) (he j) x hx)

theorem Checks.rep (hc : Checks m k C) (hK : IsCompact K) (hh : Held (Wkp.value k U) K) :
    ∃ f, Rep U f ∧ ∀ x ∈ D₊, ‖f x‖ ≤ C * ‖U‖ := by
  obtain ⟨u,f,ht,hf⟩ := smooth_dense U hK hh
  obtain ⟨g,hg,_,hb⟩ := hc.limit ht (fun j ↦ (hf j).1) (fun j ↦ (hf j).2.2)
  exact ⟨g,hg,hb⟩

end WallSobolev

end RobustWave
