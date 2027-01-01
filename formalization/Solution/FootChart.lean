module

public import Solution.WallOverlap

/-! Smooth local recovery of the wall foot and normal parameter near a prepared boundary point. -/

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


structure WallChart (B : Body d X) where
  p : X
  center : Vec d
  A : Flight B p center
  ρ : Vec d → ℝ
  inv : Vec d × ℝ → Vec d × ℝ

namespace WallChart
variable {W W' : WallChart B} {r r' : X} {z : Vec d}

def Here (W : WallChart B) (x : Vec d) :=
  W.A.Prepared x ∧ Boundary B W.p W.ρ x ∧ Reverses (W.A.collarMap W.ρ) (x,0) W.inv

def c (W : WallChart B) := chartAt (Vec d) W.p

def At (W : WallChart B) (r : X) := r ∈ W.c.source ∧ W.Here (W.c r)

def read (W : WallChart B) (x : Vec d) : Vec d × ℝ := W.inv (x,0)

def value (W : WallChart B) (r : X) : X × ℝ :=
  (W.c.symm (W.read (W.c r)).1,(W.read (W.c r)).2)

theorem Here.eq (h : W.Here x) : W.read x = (x,0) := by
  have he := h.2.2.at_point
  rw [h.1.collar_zero h.2.1] at he
  exact he

theorem Here.fwd (h : W.Here x) :
    ∀ᶠ b in 𝓝 (x,(0:ℝ)), SmAt W.inv b ∧ W.A.collarMap W.ρ (W.inv b) = b := by
  have he := h.2.2.1
  rwa [h.1.collar_zero h.2.1] at he

theorem Here.near (h : W.Here x) : ∀ᶠ y in 𝓝 x, W.ρ y = 0 → W.Here y := by
  have ht : Tendsto (fun y : Vec d ↦ (y,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [h.1.near,h.2.1.near,ht.eventually h.fwd.eventually_nhds,
    ht.eventually h.2.2.2.eventually_nhds] with y hp hb hf hi
  intro hz
  refine ⟨hp,hb hz,?_,hi⟩
  rw [hp.collar_zero (hb hz)]
  exact hf

theorem Here.unpack (h : W.Here x) :
    ∀ᶠ y in 𝓝 x, SmAt W.read y ∧
      W.A.alongNormal W.ρ (W.read y) = y ∧ W.ρ (W.read y).1 = 0 := by
  have ht : Tendsto (fun y : Vec d ↦ (y,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [ht.eventually h.fwd] with y hy
  refine ⟨hy.1.comp y (f:=fun y ↦ (y,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const),?_,?_⟩
  · exact congr_arg Prod.fst hy.2
  · exact congr_arg Prod.snd hy.2

theorem Here.read_tend (h : W.Here x) : Tendsto W.read (𝓝 x) (𝓝 (x,0)) := by
  have he := h.unpack.self_of_nhds.1.continuousAt.tendsto
  rwa [h.eq] at he

theorem Here.read_here (h : W.Here x) : ∀ᶠ y in 𝓝 x, W.Here (W.read y).1 := by
  filter_upwards [(continuousAt_fst.tendsto.comp h.read_tend).eventually h.near,h.unpack]
    with y he hu
  exact he hu.2.2

theorem At.near (h : W.At r) (hB : Admissible B) :
    ∀ᶠ s in 𝓝 r, s ∈ frontier B.D → W.At s := by
  have he := W.c.continuousAt h.1
  have hr := h.2.2.1
  have hz : ∀ᶠ s in 𝓝 r, s ∈ B.D ↔ W.ρ (W.c s) ≤ 0 := by
    filter_upwards [he.eventually hr.2.2.2.2,W.c.open_source.eventually_mem h.1] with s hs hi
    change W.c.symm (W.c s) ∈ B.D ↔ _ at hs
    rw [W.c.left_inv hi] at hs
    exact hs
  filter_upwards [hz.eventually_nhds,he.eventually h.2.near,W.c.open_source.eventually_mem h.1]
    with s hs hb hi
  intro hw
  have hm := hw.1
  rw [←hB.2.2.2.1,closure_closure,hB.2.2.2.1] at hm
  refine ⟨hi,hb (le_antisymm (hs.self_of_nhds.mp hm) ?_)⟩
  by_contra! hn
  apply hw.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hs,(hr.2.1.continuous.continuousAt.comp
    (W.c.continuousAt hi)).eventually (gt_mem_nhds hn)] with u hu hu'
  exact hu.mpr hu'.le

variable [IsManifold (Iₑ d) ∞ X]

theorem exists_at (hB : Admissible B) (hr : r ∈ frontier B.D) : ∃ W : WallChart B, W.At r := by
  obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 r hr
  obtain ⟨A⟩ := flight hB (mem_chart_target (Vec d) r)
  have hp := A.prepared hB
  have hb := boundary_center hρ
  exact ⟨⟨r,_,A,ρ,A.reverse ρ _⟩,mem_chart_source _ _,hp,hb,hp.reverse_spec hB hb⟩

end WallChart

end Rays

end RobustWave
