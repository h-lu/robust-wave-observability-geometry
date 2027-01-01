module

public import Solution.ContactExclusion
public import Solution.QuadraticTouch
public import Solution.WitnessConsequences
public import Solution.FirstTouch

/-! Closed coordinate representatives, with both local directions of transport for the maximum tests. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}


omit [MeasurableSpace X]

def chartSet (p : X) (F : Set (ℝ × X)) := closure ((decode (d:=d) p) ⁻¹' F)

variable {r : ℝ × X}

theorem decode_coord (hr : r.2 ∈ (chartAt (Vec d) p).source) :
    decode (d:=d) p (coord p r) = r := by simp [decode,coord,(chartAt (Vec d) p).left_inv hr]

theorem coord_decode (hz : z.2 ∈ (chartAt (Vec d) p).target) :
    coord p (decode p z) = z := by simp [decode,coord,(chartAt (Vec d) p).right_inv hz]

theorem chartSet_mem (hr : r.2 ∈ (chartAt (Vec d) p).source) (h : r ∈ F) :
    coord p r ∈ chartSet (d:=d) p F := subset_closure (show decode p (coord p r) ∈ F by
      rwa [decode_coord hr])

variable [IsManifold (Iₑ d) ∞ X]

theorem from_chartSet (hF : IsClosed F) (hz : z.2 ∈ (chartAt (Vec d) p).target)
    (h : z ∈ chartSet p F) : decode p z ∈ F := by
  by_contra hn
  have he := (decode_regular (z:=z) hz).continuousAt.eventually
    (hF.isOpen_compl.eventually_mem hn)
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp h).and_eventually he).exists
  exact hy' hy

omit [IsManifold (Iₑ d) ∞ X] in
theorem target_near (hz : z.2 ∈ (chartAt (Vec d) p).target) :
    ∀ᶠ y in 𝓝 z, y.2 ∈ (chartAt (Vec d) p).target :=
  continuousAt_snd.eventually ((chartAt (Vec d) p).open_target.eventually_mem hz)

theorem coord_within (hr : r.2 ∈ (chartAt (Vec d) p).source) (F : Set (ℝ × X)) :
    Tendsto (coord (d:=d) p) (𝓝[F] r) (𝓝[chartSet p F] (coord p r)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(coord_regular hr).continuousAt.continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually
    ((chartAt (Vec d) p).open_source.eventually_mem hr))] with x hx hs
  exact chartSet_mem hs hx

theorem decode_within (hz : z.2 ∈ (chartAt (Vec d) p).target) (hF : IsClosed F) :
    Tendsto (decode p) (𝓝[chartSet p F] z) (𝓝[F] (decode p z)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(decode_regular hz).continuousAt.continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (target_near hz)]
    with w hw ht
  exact from_chartSet hF ht hw

end Rays

end RobustWave
