module

public import Solution.FootChart
public import Solution.Green

/-! The local normal inverses determine common foot and signed distance germs across all chart overlaps. -/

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

variable [IsManifold (Iₑ d) ∞ X]
theorem Here.trans (hB : Admissible B) (h : W.Here x) (hx : x ∈ (changeChart W.p W'.p).source)
    (h' : W'.Here (changeChart W.p W'.p x)) :
    ∀ᶠ y in 𝓝 x, W'.read (changeChart W.p W'.p y) =
      (changeChart W.p W'.p (W.read y).1,(W.read y).2) := by
  let T := changeChart (d:=d) W.p W'.p
  have he := h.1.normal_map hB h.2.1 hx h'.1 h'.2.1
  have ht : Tendsto (fun b : Vec d × ℝ ↦ (T b.1,b.2)) (𝓝 (x,0)) (𝓝 (T x,0)) :=
    ((T.continuousAt hx).comp continuousAt_fst).prodMk_nhds continuousAt_snd
  filter_upwards [h.read_tend.eventually he,h.unpack,
    (ht.comp h.read_tend).eventually h'.2.2.2] with y hy hu hi
  obtain ⟨h₁,h₂⟩ := hy hu.2.2
  have hg : W'.A.collarMap W'.ρ (T (W.read y).1,(W.read y).2) = (T y,0) := by
    exact Prod.ext (h₂.symm.trans (congr_arg T hu.2.1)) h₁
  change W'.inv (W'.A.collarMap W'.ρ (T (W.read y).1,(W.read y).2)) = _ at hi
  rw [hg] at hi
  exact hi

theorem At.compat (hB : Admissible B) (h : W.At r) (h' : W'.At r) :
    W.value =ᶠ[𝓝 r] W'.value := by
  let T := changeChart (d:=d) W.p W'.p
  have hx : W.c r ∈ T.source := ⟨W.c.map_source h.1,by
    change W.c.symm (W.c r) ∈ W'.c.source
    rw [W.c.left_inv h.1]
    exact h'.1⟩
  have he (u) (hu : u ∈ W.c.source) : T (W.c u) = W'.c u :=
    congr_arg W'.c (W.c.left_inv hu)
  have hu : W'.Here (T (W.c r)) := by rw [he r h.1]; exact h'.2
  have ht := h.2.trans hB hx hu
  have hs := ((continuousAt_fst.tendsto.comp h.2.read_tend).eventually (changeChart_inv hx))
  filter_upwards [(W.c.continuousAt h.1).eventually ht,(W.c.continuousAt h.1).eventually hs,
    W.c.open_source.eventually_mem h.1] with u ht' hs' hc
  change W.c.symm (W.read (W.c u)).1 = W'.c.symm (T (W.read (W.c u)).1) at hs'
  change W'.read (T (W.c u)) = (T (W.read (W.c u)).1,(W.read (W.c u)).2) at ht'
  rw [he u hc] at ht'
  simp only [value,ht',hs']

def Agrees (B : Body d X) (g : X → X × ℝ) :=
  ∀ r ∈ frontier B.D, ∀ W : WallChart B, W.At r → g =ᶠ[𝓝 r] W.value

theorem collar_exists [T2Space X] (hB : Admissible B) : ∃ g, Agrees B g := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  let : Nonempty X := hB.2.2.1.nonempty.to_type
  let U := fun W : WallChart B ↦ {r | r ∈ frontier B.D → W.At r}
  have hu (r) (hr : r ∈ frontier B.D) : ∃ W, U W ∈ 𝓝 r := by
    obtain ⟨W,hW⟩ := exists_at hB hr
    exact ⟨W,hW.near hB⟩
  obtain ⟨g,hg⟩ := paste_germs hB.wall_compact U value hu
    (fun _ hr _ _ hi hj ↦ At.compat hB (hi hr) (hj hr))
  exact ⟨g,fun _ hr W h ↦ hg _ hr W (fun _ ↦ h)⟩

end WallChart

end Rays

end RobustWave
