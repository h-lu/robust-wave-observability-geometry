module

public import Solution.PositiveOutward

/-! Uniform order for a test in an arbitrary fixed chart. The spatial projection leaves all extra parameters unchanged. -/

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

def coordProj (B : Body d X) (g : X → X × ℝ) (p : X) (z : Vec d) :=
  chartAt (Vec d) p (project B g ((chartAt (Vec d) p).symm z))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}

theorem Agrees.foot (hg : Agrees B g) (h : W.Here x) :
    ∀ᶠ y in 𝓝 x, W.c.symm y ∉ B.D → coordProj B g W.p y = (W.read y).1 := by
  have ha : W.At (W.c.symm x) := ⟨W.c.map_target h.2.1.1,by rw [W.c.right_inv h.2.1.1]; exact h⟩
  have he := (W.c.symm.continuousAt h.2.1.1).eventually (hg _ ha.wall W ha)
  filter_upwards [he,h.read_here,W.c.open_target.eventually_mem h.2.1.1] with y hy hh hs
  intro hn
  change W.c (project B g (W.c.symm y)) = _
  rw [project_out g hn,hy,value,W.c.right_inv hs]
  exact W.c.right_inv hh.2.1.1

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Agrees.order (hg : Agrees B g) {S : E × Vec d → ℝ}
    (hx : x ∈ (chartAt (Vec d) p).target)
    (hm : (chartAt (Vec d) p).symm x ∈ B.D)
    (hS : ContDiffAt ℝ 1 S (a,x))
    (hp : (chartAt (Vec d) p).symm x ∈ frontier B.D → ∃ ρ, Boundary B p ρ x ∧
      0 < fderiv ℝ S (a,x) (0,unitOut B p ρ x)) :
    ∀ᶠ z in 𝓝 (a,x), S (z.1,coordProj B g p z.2) ≤ S z := by
  let C := chartAt (Vec d) p
  have hi : ∀ᶠ z in 𝓝 (a,x), C.symm z.2 ∈ B.D → S (z.1,coordProj B g p z.2) ≤ S z := by
    filter_upwards [continuousAt_snd.eventually (C.open_target.eventually_mem hx)] with z hz
    intro h
    unfold coordProj
    rw [project_mem g h,(chartAt (Vec d) p).right_inv hz]
  by_cases h : C.symm x ∈ interior B.D
  · have he := (C.symm.continuousAt hx).eventually (mem_interior_iff_mem_nhds.mp h)
    exact (hi.and (continuousAt_snd.eventually he)).mono fun _ hh ↦ hh.1 hh.2
  obtain ⟨ρ,hb,hd⟩ := hp ⟨subset_closure hm,h⟩
  obtain ⟨A⟩ := flight hB hx
  let Z : WallChart B := ⟨p,x,A,ρ,A.reverse ρ x⟩
  have hz : Z.Here x := ⟨A.prepared hB,hb,(A.prepared hB).reverse_spec hB hb⟩
  filter_upwards [hi,hz.increase hB hS hd,continuousAt_snd.eventually (hg.foot hz)]
    with z he hv hf
  by_cases hn : C.symm z.2 ∈ B.D
  · exact he hn
  · exact (hf hn).symm ▸ hv hn

end WallChart

end Rays

end RobustWave
