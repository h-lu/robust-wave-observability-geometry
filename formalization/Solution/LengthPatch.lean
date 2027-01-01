module

public import Solution.OpenLinks
public import Solution.PastedAction

/-! Near the physical diagonal the common squared length is continuous, nonnegative, and separates distinct points. -/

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

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}


def sound (L : X × X → ℝ) (z : X × X) :=
  ContinuousAt L z ∧ 0 ≤ L z ∧ (L z = 0 → z.1=z.2)

def localPair (p : X) (z : X × X) := (chartAt (Vec d) p z.1,chartAt (Vec d) p z.2)

omit [MeasurableSpace X] in
theorem localPair_cont {z : X × X} (h₁ : z.1 ∈ (chartAt (Vec d) p).source)
    (h₂ : z.2 ∈ (chartAt (Vec d) p).source) : ContinuousAt (localPair (d:=d) p) z :=
  (((chartAt _ p).continuousAt h₁).comp continuousAt_fst).prodMk_nhds
    (((chartAt _ p).continuousAt h₂).comp continuousAt_snd)

variable {r₀ : X}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem LengthGerm.zero (h : LengthGerm B L₀) (hr : r₀ ∈ B.D) : L₀ (r₀,r₀) = 0 := by
  obtain ⟨A⟩ := flight hB (mem_chart_target (Vec d) r₀)
  have hh := A.prepared hB
  exact (h r₀ hr _ _ A ⟨mem_chart_source _ _,hh⟩).eq_of_nhds.trans hh.action_zero

theorem LengthGerm.near (h : LengthGerm B L₀) (hr : r₀ ∈ B.D) :
    ∀ᶠ z in 𝓝 (r₀,r₀), sound L₀ z := by
  let c := chartAt (Vec d) r₀
  obtain ⟨A⟩ := flight hB (mem_chart_target (Vec d) r₀)
  have hh := A.prepared hB
  have he := (h r₀ hr _ _ A ⟨mem_chart_source _ _,hh⟩).eventuallyEq_nhds
  have hc := c.open_source.eventually_mem (mem_chart_source _ r₀)
  have ht : ContinuousAt (localPair (d:=d) r₀) (r₀,r₀) :=
    localPair_cont (mem_chart_source _ _) (mem_chart_source _ _)
  filter_upwards [he,ht.eventually hh.2.2,continuousAt_fst.eventually hc,
    continuousAt_snd.eventually hc] with z hz ha hx hy
  have hs := ha.len_sq
  rw [show A.action (localPair r₀ z) = L₀ z from hz.eq_of_nhds.symm] at hs
  have hpos := sq_nonneg (A.len (localPair r₀ z))
  refine ⟨ContinuousAt.congr ((ha.reg hB).continuousAt.comp (localPair_cont hx hy))
    hz.symm,by linarith only [hs,hpos],?_⟩
  intro hzero
  apply c.injOn hx hy
  by_contra hn
  have hp := sq_pos_of_pos (ha.len_pos hn)
  linarith only [hp,hs,hzero]

end Rays

end RobustWave
