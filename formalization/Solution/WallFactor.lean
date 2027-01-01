module

public import Solution.WallParameter

/-! A globally smooth signed wall factor with unit inward derivative, valid also when the wall is empty. -/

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

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}
variable {ρ σ : Vec d → ℝ} {q : X} {g : X → X × ℝ} {r : X → ℝ}
variable {W : WallChart B}
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation "Iᵣ" => 𝓘(ℝ, ℝ)
open WallChart
open Lorentz Repair


structure Factor (B : Body d X) (r : X → ℝ) : Prop where
  reg : ContMDiff (Iₑ d) Iᵣ ∞ r
  inner : ∀ x ∈ interior B.D, 0 < r x
  outer : ∀ x ∉ B.D, r x < 0
  on : ∀ x ∈ frontier B.D, r x = 0
  slope : ∀ x ∈ frontier B.D, normalD B r x = -1

def fixed (r : X → ℝ) (y : ℝ × X) := r y.2

theorem Factor.fixed_reg (h : Factor B r) : ContMDiff (Iₛ d) Iᵣ ∞ (fixed r) :=
  h.reg.comp contMDiff_snd

theorem Factor.zero (h : Factor B r) (hp : r p = 0) : p ∈ frontier B.D :=
  ⟨subset_closure (by by_contra hn; exact (h.outer p hn).ne hp),fun hi ↦ (h.inner p hi).ne' hp⟩

theorem Factor.nonnegative (h : Factor B r) (hp : p ∈ B.D) : 0 ≤ r p := by
  by_cases hi : p ∈ interior B.D
  · exact (h.inner _ hi).le
  exact (h.on _ ⟨subset_closure hp,hi⟩).ge

variable [IsManifold (Iₑ d) ∞ X]

theorem Factor.positive_denom (h : Factor B r) (hB : Admissible B) (z : ℝ × X) :
    0 < Dirichlet.denom B (fixed r) z := by
  have he : dt (fixed r) z = 0 := deriv_const z.1 (r z.2)
  change 0 < gradDot B r r z.2 - dt (fixed r) z * dt (fixed r) z + r z.2^2
  rw [he,zero_mul,sub_zero]
  by_cases hz : r z.2 = 0
  · rw [wall_gradient hB h.reg h.on (h.zero hz),h.slope _ (h.zero hz),hz]
    norm_num
  exact add_pos_of_nonneg_of_pos (gradDot_self_nonneg _ _ _) (sq_pos_of_ne_zero hz)

variable [T2Space X] [SecondCountableTopology X]

theorem factor_exists (hB : Admissible B) : ∃ r, Factor B r := by
  classical
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨g,hg⟩ := collar_exists hB
  let t := fun x ↦ -(g x).2
  let U := {y | ContMDiffAt (Iₑ d) Iᵣ ∞ t y ∧
     (y ∈ interior B.D → (g y).2 < 0) ∧ (y ∉ B.D → 0 < (g y).2)}
  have hs : frontier B.D ⊆ interior U :=
    fun _ hp ↦ mem_interior_iff_mem_nhds.mpr (hg.parameter hB hp)
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (Iₑ d)
    isOpen_interior.isClosed_compl isClosed_frontier (disjoint_compl_left.mono_right hs) (n:=⊤)
  let s := fun x ↦ if x ∈ B.D then (1:ℝ) else -1
  let r := fun x ↦ χ x * t x + (1-χ x) * s x
  have he (x : X) (hx : x ∈ frontier B.D) : r =ᶠ[𝓝 x] t := by
    filter_upwards [h₁.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp only [r,hy,one_mul,sub_self,zero_mul,add_zero]
  have hh (x : X) (hx : x ∉ interior U) : r =ᶠ[𝓝 x] s := by
    filter_upwards [h₀.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp only [r,hy,zero_mul,sub_zero,one_mul,zero_add]
  refine ⟨r,?_,?_,?_,?_,fun _ hx ↦ hg.normal hB hx (he _ hx)⟩
  · intro x
    by_cases hw : x ∈ frontier B.D
    · exact (interior_subset (hs hw) : x ∈ U).1.congr_of_eventuallyEq (he x hw)
    have hsx : ContMDiffAt (Iₑ d) Iᵣ ∞ s x := by
      by_cases h : x ∈ B.D
      · have hi : x ∈ interior B.D := by
          by_contra hn
          exact hw ⟨subset_closure h,hn⟩
        exact (contMDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
          ((isOpen_interior.eventually_mem hi).mono fun _ hy ↦ ite_eq_left (interior_subset hy))
      exact (contMDiffAt_const (c:=(-1:ℝ))).congr_of_eventuallyEq
        ((hB.2.1.isClosed.isOpen_compl.eventually_mem h).mono fun _ hy ↦ ite_eq_right hy)
    by_cases hu : x ∈ interior U
    · exact ((χ.contMDiff x).mul (interior_subset hu : x ∈ U).1).add
        ((contMDiffAt_const.sub (χ.contMDiff x)).mul hsx)
    exact hsx.congr_of_eventuallyEq (hh x hu)
  · intro x hx
    have hx' : s x = 1 := ite_eq_left (interior_subset hx)
    by_cases hu : x ∈ interior U
    · have ht : 0 < t x := neg_pos.mpr ((interior_subset hu : x ∈ U).2.1 hx)
      simp only [r,hx',mul_one]
      rcases (hχ x).1.eq_or_lt with hh|hh
      · rw [←hh]
        norm_num
      nlinarith [(hχ x).2,mul_pos hh ht]
    rw [(hh x hu).eq_of_nhds,hx']
    exact zero_lt_one
  · intro x hx
    have hx' : s x = -1 := ite_eq_right hx
    by_cases hu : x ∈ interior U
    · have ht : t x < 0 := neg_neg_of_pos ((interior_subset hu : x ∈ U).2.2 hx)
      simp only [r,hx']
      rcases (hχ x).1.eq_or_lt with hh|hh
      · rw [←hh]
        norm_num
      nlinarith [(hχ x).2,mul_neg_of_pos_of_neg hh ht]
    rw [(hh x hu).eq_of_nhds,hx']
    exact neg_one_lt_zero
  intro x hx
  rw [(he x hx).eq_of_nhds]
  simp [t,(hg.wall hB hx).1]

end Rays

end RobustWave
