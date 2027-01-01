module

public import Solution.FreeRemainder

/-! Strong compactness of the displacement paths and of the middle velocity in H⁻¹. The potential itself need not converge strongly. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

namespace Run
open BoundedContinuousFunction

theorem cauchy_frames (R : ℕ → Run hB b M n) (hf : Free B b O n)
    (hp : Tendsto (fun j ↦ (R j).pay (J b ×ˢ O)) atTop (𝓝 0))
    (hd : CauchySeq (fun j ↦ (R j).sectionD))
    (hz : CauchySeq (fun j ↦ (R j).dZ 0)) :
    CauchySeq (fun j ↦ (R j).sectionU) ∧ CauchySeq (fun j ↦ (R j).Z 0) := by
  obtain ⟨C,hC,h⟩ := hf
  let W := J b ×ˢ O
  let d₁ (p : ℕ × ℕ) := dist (R p.1).sectionD (R p.2).sectionD
  let d₂ (p : ℕ × ℕ) := dist ((R p.1).dZ 0) ((R p.2).dZ 0)
  have h₁ : Tendsto d₁ atTop (𝓝 0) := cauchySeq_iff_tendsto_dist_atTop_0.mp hd
  have h₂ : Tendsto d₂ atTop (𝓝 0) := cauchySeq_iff_tendsto_dist_atTop_0.mp hz
  let g (p : ℕ × ℕ) := shortFactor b 0 * C *
    (d₁ p * rootDuration b + ((R p.1).pay W + (R p.2).pay W))
  have ht₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have ht₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g,W,Function.comp_def] using!
      (((h₁.mul_const (rootDuration b)).add ((hp.comp ht₁).add (hp.comp ht₂))).const_mul (shortFactor b 0*C))
  have h₀ : 0 ∈ J b := ⟨neg_nonpos.mpr (R 0).hb.le,(R 0).hb.le⟩
  have hs (p : ℕ × ℕ) (t) (ht : t ∈ J b) := (R p.1).diff_size (R p.2) hC h ht
  constructor
  · rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (g := fun p ↦ g p + d₁ p) ?_
      (by simpa using! hg.add h₁)
    intro p
    refine u_sup _ _ (add_nonneg (((R p.1).residual (R p.2)).size_nn 0 |>.trans (hs p _ h₀))
      dist_nonneg) (fun t ht ↦ ?_)
    exact ((R p.1).diff_frame (R p.2) ht).1.trans (add_le_add (hs p t ht) le_rfl)
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (g := fun p ↦ g p + d₂ p) ?_
    (by simpa using! hg.add h₂)
  exact fun p ↦ ((R p.1).diff_frame (R p.2) h₀).2.trans (add_le_add (hs p 0 h₀) le_rfl)

theorem take_limit (R : ℕ → Run hB b M n)
    (hu : CauchySeq (fun j ↦ (R j).sectionU)) :
    ∃ U : ℝ → Lp (Vec n) 2 B.vol, ContinuousOn U (J b) ∧
      TendstoUniformlyOn (fun j ↦ (R j).U) U atTop (J b) := by
  classical
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hu
  let U (t : ℝ) := if ht : t ∈ J b then v ⟨t,ht⟩ else 0
  refine ⟨U,continuousOn_iff_continuous_domRestrict.mpr ?_,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · have he : (J b).domRestrict U = ⇑v := by ext1 t; simp [U,Set.domRestrict]
    rw [he]
    exact v.continuous
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hv ε hε)] with j hj t ht
  rw [dist_comm,show U t = v ⟨t,ht⟩ by simp [U,ht]]
  exact lt_of_le_of_lt (dist_coe_le_dist (f := (R j).sectionU) (g := v) ⟨t,ht⟩) hj

end Run

end Endpoint

end RobustWave
