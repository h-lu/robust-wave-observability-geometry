module

public import Solution.AngleStrict

/-! First contact on a compact time slab. Select the earliest zero in a deformation parameter and use the intermediate value theorem on each fiber. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}
open scoped Real
variable (P : Frame W a) {y : Vec 2} {d r s u w : ℝ}
variable {l c : ℝ}

section
variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    {g : ℝ → X → ℝ}

theorem first_touch (hK : IsCompact K)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, ContinuousAt (Function.uncurry g) (t,x))
    (h₀ : ∀ x ∈ K, g 0 x < 0) (h₁ : ∃ x ∈ K, 0 ≤ g 1 x) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ x ∈ K, g t x = 0 ∧ ∀ y ∈ K, g t y ≤ 0 := by
  let U := Icc (0:ℝ) 1 ×ˢ K
  let V := {p | p ∈ U ∧ Function.uncurry g p = 0}
  have hv : IsCompact V := by
    have hu : IsCompact U := isCompact_Icc.prod hK
    have hg : ContinuousOn (Function.uncurry g) U := fun p hp ↦
      (hc p.1 hp.1 p.2 hp.2).continuousWithinAt
    exact hu.of_isClosed_subset (hu.isClosed.isClosed_eq hg continuousOn_const) (fun _ h ↦ h.1)
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : X) (hx : x ∈ K) (he : 0 ≤ g t x) :
      ∃ u ∈ Icc 0 t, g u x = 0 := by
    have h : ContinuousOn (fun u ↦ g u x) (Icc 0 t) := by
      intro u hu
      apply ContinuousAt.continuousWithinAt
      exact (hc u ⟨hu.1,hu.2.trans ht.2⟩ x hx).comp (f := fun u ↦ (u,x))
        (continuousAt_id.prodMk_nhds continuousAt_const)
    exact intermediate_value_Icc ht.1 h ⟨(h₀ _ hx).le,he⟩
  obtain ⟨x,hx,he⟩ := h₁
  obtain ⟨u,hu,hux⟩ := hz 1 (right_mem_Icc.mpr zero_le_one) x hx he
  obtain ⟨⟨r,y⟩,⟨⟨hr,hy⟩,hry⟩,hm⟩ := hv.exists_isMinOn
    ⟨(u,x),⟨hu,hx⟩,hux⟩ continuous_fst.continuousOn
  refine ⟨r,hr,y,hy,hry,?_⟩
  intro z hz'
  by_contra! hn
  obtain ⟨v,hv',he'⟩ := hz r hr z hz' hn.le
  have hrv : r ≤ v := hm (show (v,z) ∈ V from ⟨⟨⟨hv'.1,hv'.2.trans hr.2⟩,hz'⟩,he'⟩)
  exact hn.ne ((hrv.antisymm hv'.2) ▸ he'.symm)
end

def slab (F : Set (ℝ × Vec 2)) (d : ℝ) := {z | z ∈ F ∧ |z.1| ≤ d}

theorem Contact.slab_compact (D : Contact W b F) (d : ℝ) : IsCompact (slab F d) :=
  D.compact.inter_right (isClosed_le continuous_fst.abs continuous_const)

theorem slab_interior (ht : |z.1| < d) :
    ∀ᶠ w in 𝓝[F] z, w ∈ slab F d := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (continuous_fst.abs.continuousAt.eventually_lt continuousAt_const ht)] with w hw he
  exact ⟨hw,he.le⟩

theorem slab_endpoint (h : |t| ≤ d) (he : ¬ |t| < d) : t = -d ∨ t = d := by
  rcases le_total 0 t with ht|ht
  · right
    rw [abs_of_nonneg ht] at h he
    exact h.antisymm (le_of_not_gt he)
  · left
    rw [abs_of_nonpos ht] at h he
    linarith


end DiskUpper

end RobustWave
