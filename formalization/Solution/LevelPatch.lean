module

public import Solution.Flatten
public import Solution.InducedIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Use one kind of chart for both the interior and the wall. In interior charts the edge of the positive half-space simply misses the patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))

theorem Admissible.local_level (hB : Admissible B) {p} (hp : p ∈ B.D) :
    ∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ fderiv ℝ ρ (chartAt V p p) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (chartAt V p p), (chartAt V p).symm y ∈ B.D ↔ ρ y ≤ 0 := by
  by_cases hi : p ∈ interior B.D
  · let c := chartAt V p
    let L := (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)
    let ρ := fun y ↦ L y - (L (c p) + 1)
    refine ⟨ρ,L.contDiff.sub contDiff_const,?_,?_⟩
    · have hd : fderiv ℝ ρ (c p) = L := (L.hasFDerivAt.sub_const _).fderiv
      rw [hd]
      intro h
      have hh := DFunLike.congr_fun h (axis 0)
      simp [L,axis] at hh
    · have ht : (c.symm ⁻¹' interior B.D) ∈ 𝓝 (c p) :=
        c.symm.continuousAt (mem_chart_target _ _) (isOpen_interior.mem_nhds (by simpa [c]))
      have hn : ∀ᶠ y in 𝓝 (c p), L y < L (c p) + 1 :=
        L.continuous.continuousAt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [ht,hn] with y hy hy'
      exact iff_of_true (interior_subset hy) (sub_nonpos.mpr hy'.le)
  obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 p ⟨subset_closure hp,hi⟩
  exact ⟨ρ,hρ.1,hρ.2.2.1,hρ.2.2.2⟩

structure Patch (B : Body (m+1) X) where
  p : X
  ρ : V → ℝ
  e : OpenPartialHomeomorph V V
  reg : ContDiff ℝ ∞ ρ
  regE : ∀ y ∈ e.source, ContDiffAt ℝ ∞ e y
  regS : ∀ z ∈ e.target, ContDiffAt ℝ ∞ e.symm z
  target : e.target ⊆ (chartAt V p).target
  level : ∀ z ∈ e.target, (chartAt V p).symm z ∈ B.D ↔ ρ z ≤ 0
  coord : ∀ y ∈ e.source, ρ (e y) = -y 0

namespace Patch
variable (P : Patch B)
abbrev c := chartAt V P.p
def ψ := P.e.trans P.c.symm
theorem src : P.ψ.source = P.e.source :=
  Set.Subset.antisymm inter_subset_left fun _ hy ↦ ⟨hy,P.target (P.e.map_source hy)⟩
theorem to_chart {y} (hy : y ∈ P.e.source) : P.e y ∈ P.c.target :=
  P.target (P.e.map_source hy)
theorem to_patch {y} (hy : y ∈ P.e.source) : P.ψ y ∈ P.ψ.target :=
  P.ψ.map_source (P.src.symm ▸ hy)
theorem chart_source {x} (hx : x ∈ P.ψ.target) : x ∈ P.c.source := hx.1
theorem chart_target {x} (hx : x ∈ P.ψ.target) : P.c x ∈ P.e.target := hx.2

theorem differential : P.e.MDifferentiable Iₘ Iₘ :=
  ⟨fun y hy ↦ ((P.regE y hy).differentiableAt (by simp)).mdifferentiableAt.mdifferentiableWithinAt,
   fun y hy ↦ ((P.regS y hy).differentiableAt (by simp)).mdifferentiableAt.mdifferentiableWithinAt⟩

theorem bij {y} (hy : y ∈ P.e.source) : Function.Bijective (fderiv ℝ P.e y) := by
  have hh := P.differential.mfderiv_bijective hy
  rw [mfderiv_eq_fderiv] at hh
  exact hh

theorem inside {y} (hy : y ∈ P.e.source) : P.ψ y ∈ B.D ↔ 0 ≤ y 0 := by
  rw [show P.ψ y = P.c.symm (P.e y) from rfl,P.level _ (P.e.map_source hy),P.coord _ hy]
  simp

theorem inner_iff {y} (hy : y ∈ P.e.source) : P.ψ y ∈ interior B.D ↔ 0 < y 0 := by
  rw [mem_interior_iff_mem_nhds,← P.ψ.map_nhds_eq (P.src.symm ▸ hy),mem_map]
  constructor
  · intro hi
    by_contra! hn
    have hm : IsLocalMin (EuclideanSpace.proj 0 : V →L[ℝ] ℝ) y := by
      filter_upwards [hi,P.e.open_source.mem_nhds hy] with z hz hz'
      exact hn.trans ((P.inside hz').mp hz)
    have he := hm.fderiv_eq_zero
    rw [ContinuousLinearMap.fderiv] at he
    have hh := DFunLike.congr_fun he (axis 0)
    simp [axis] at hh
  · intro h
    filter_upwards [(half_open m).mem_nhds (show y ∈ half m from h),
      P.e.open_source.mem_nhds hy] with z hz hz'
    exact (P.inside hz').mpr (le_of_lt hz)

theorem wall_iff (hB : Admissible B) {y} (hy : y ∈ P.e.source) :
    P.ψ y ∈ frontier B.D ↔ y 0 = 0 := by
  have hclosed : closure B.D = B.D := by
    rw [← hB.2.2.2.1,closure_closure]
  rw [frontier,hclosed,Set.mem_sdiff,P.inside hy,P.inner_iff hy]
  exact ⟨fun h ↦ le_antisymm (not_lt.mp h.2) h.1,by intro h; simp [h]⟩

end Patch

theorem Admissible.patch (hB : Admissible B) {x} (hx : x ∈ B.D) :
    ∃ P : Patch B, x ∈ P.ψ.target := by
  obtain ⟨ρ,hr,hn,hl⟩ := hB.local_level hx
  let c := chartAt V x
  obtain ⟨e,he,ht,hs,hd,hc⟩ := level_chart hr hn
    (inter_mem (c.open_target.mem_nhds (mem_chart_target _ _)) hl)
  exact ⟨⟨x,ρ,e,hr,hd,hs,fun _ ha ↦ (ht ha).1,fun _ ha ↦ (ht ha).2,hc⟩,mem_chart_source _ _,he⟩

end RobustWave
