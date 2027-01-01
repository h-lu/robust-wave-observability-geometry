module

public import Solution.GermIncrease

/-! The geodesic normal projection, continuous on a neighborhood and fixing the physical domain pointwise. -/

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
variable {ρ σ : Vec d → ℝ} {q : X}


namespace WallChart
variable {W W' : WallChart B} {r r' : X} {z : Vec d}

variable {g : X → X × ℝ}

theorem At.wall (h : W.At r) : r ∈ frontier B.D := by
  have he := h.2.2.1.wall
  change W.c.symm (W.c r) ∈ frontier B.D at he
  rwa [W.c.left_inv h.1] at he

theorem At.value_eq (h : W.At r) : W.value r = (r,0) := by
  rw [value,h.2.eq]
  exact Prod.ext (W.c.left_inv h.1) rfl

theorem At.cont (h : W.At r) : ContinuousAt W.value r := by
  have ht := (h.2.read_tend.comp (W.c.continuousAt h.1).tendsto)
  unfold ContinuousAt
  rw [h.value_eq]
  have he := (W.c.symm.continuousAt (W.c.map_source h.1)).tendsto
  rw [W.c.left_inv h.1] at he
  exact (he.comp (continuousAt_fst.tendsto.comp ht)).prodMk_nhds (continuousAt_snd.tendsto.comp ht)

theorem At.on_wall (h : W.At r) : ∀ᶠ s in 𝓝 r, (W.value s).1 ∈ frontier B.D :=
  ((W.c.continuousAt h.1).eventually h.2.read_here).mono fun _ hs ↦ hs.2.1.wall

def project (B : Body d X) (g : X → X × ℝ) (r : X) :=
  open Classical in if r ∈ B.D then r else (g r).1

theorem project_mem (g : X → X × ℝ) (hr : r ∈ B.D) : project B g r = r := by
  simp [project,hr]

theorem project_out (g : X → X × ℝ) (hr : r ∉ B.D) : project B g r = (g r).1 := by
  simp [project,hr]

theorem project_inside (g : X → X × ℝ) (hr : r ∈ interior B.D) :
    project B g =ᶠ[𝓝 r] id :=
  (isOpen_interior.eventually_mem hr).mono fun _ hs ↦ project_mem g (interior_subset hs)

variable [IsManifold (Iₑ d) ∞ X]

theorem Agrees.wall (hg : Agrees B g) (hB : Admissible B) (hr : r ∈ frontier B.D) :
    g r = (r,0) ∧ ContinuousAt g r ∧ ∀ᶠ s in 𝓝 r, (g s).1 ∈ frontier B.D := by
  obtain ⟨W,hW⟩ := exists_at hB hr
  have he := hg r hr W hW
  exact ⟨he.eq_of_nhds.trans hW.value_eq,hW.cont.congr_of_eventuallyEq he,
    (he.and hW.on_wall).mono fun _ h ↦ h.1.symm ▸ h.2⟩

theorem Agrees.projection (hg : Agrees B g) (hB : Admissible B) (hr : r ∈ B.D) :
    ContinuousAt (project B g) r ∧ ∀ᶠ s in 𝓝 r, project B g s ∈ B.D := by
  by_cases hi : r ∈ interior B.D
  · have he := project_inside g hi
    exact ⟨continuousAt_id.congr_of_eventuallyEq he,
      (he.and (isOpen_interior.eventually_mem hi)).mono fun _ h ↦ h.1.symm ▸ interior_subset h.2⟩
  obtain ⟨he,hc,hh⟩ := hg.wall hB ⟨subset_closure hr,hi⟩
  constructor
  · rw [continuousAt_def,project_mem g hr]
    intro s hs
    have ht := hc.fst.tendsto
    rw [he] at ht
    filter_upwards [hs,ht hs] with y hy hy'
    change project B g y ∈ s
    by_cases h : y ∈ B.D
    · rwa [project_mem g h]
    · rwa [project_out g h]
  filter_upwards [hh] with y hy
  by_cases h : y ∈ B.D
  · rwa [project_mem g h]
  rw [project_out g h]
  have he := hy.1
  rwa [←hB.2.2.2.1,closure_closure,hB.2.2.2.1] at he

theorem Agrees.reg (hg : Agrees B g) (hB : Admissible B) (hr : r ∈ B.D) :
    ∀ᶠ s in 𝓝 r, ContinuousAt (project B g) s ∧ project B g s ∈ B.D := by
  by_cases hi : r ∈ interior B.D
  · filter_upwards [isOpen_interior.eventually_mem hi] with s hs
    exact ⟨(hg.projection hB (interior_subset hs)).1, by
      rw [project_mem g (interior_subset hs)]; exact interior_subset hs⟩
  have hw : r ∈ frontier B.D := ⟨subset_closure hr,hi⟩
  obtain ⟨W,hW⟩ := exists_at hB hw
  have ht := W.c.continuousAt hW.1
  filter_upwards [(hg.projection hB hr).2,(hg r hw W hW).eventually_nhds,
    W.c.open_source.eventually_mem hW.1,ht.eventually hW.2.unpack,
    ht.eventually hW.2.read_here] with s hm he hs hh hh'
  refine ⟨?_,hm⟩
  by_cases h : s ∈ B.D
  · exact (hg.projection hB h).1
  have hd : ContinuousAt W.value s := by
    have hf := hh.1.continuousAt.comp (W.c.continuousAt hs)
    exact ((W.c.symm.continuousAt hh'.2.1.1).tendsto.comp hf.fst.tendsto).prodMk_nhds hf.snd.tendsto
  refine (hd.congr_of_eventuallyEq he).fst.congr_of_eventuallyEq ?_
  have hc : IsClosed B.D := hB.2.2.2.1 ▸ isClosed_closure
  exact (hc.isOpen_compl.eventually_mem h).mono fun _ hz ↦ project_out g hz

end WallChart

end Rays

end RobustWave
