module

public import Solution.VelocityLinks

/-! Stability of the angular links alone, before strict outward signs are imposed at the wall. -/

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


variable {Y : Type*} [TopologicalSpace Y] {a₀ : Y}
    {π₀ : Y → Jet d} {L : Y → Joint d} {Q : Y → TwoForm (Joint d)} {V₀ : Y → Vec d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Links.continue (h : Links B p (L a₀) (π₀ a₀) (Q a₀))
    (hx : (L a₀).1.2 ∈ (chartAt (Vec d) p).target)
    (hy : (L a₀).2.2 ∈ (chartAt (Vec d) p).target)
    (hj : ContinuousAt L a₀) (hq : ContinuousAt π₀ a₀)
    (hg : ContinuousAt Q a₀) (hv : ContinuousAt V₀ a₀)
    (hi : gForm B p (L a₀).1.2 (V₀ a₀) (V₀ a₀) = 1) :
    ∀ᶠ a in 𝓝 a₀, srcCov (π₀ a) (1,V₀ a) = 0 →
      ∃ w r, Flex B p (L a).2.2 (dstCov (π₀ a)) w ∧
        PairValue B p (L a) (π₀ a) (Q a) r (V₀ a) w < 0 := by
  by_cases ht : srcCov (π₀ a₀) (1,V₀ a₀) = 0
  · obtain ⟨w,r,hw,hh⟩ := h _ ⟨hi,ht⟩
    obtain ⟨f,hf,he⟩ := hw.extend hB hy
    let Z := fun a ↦ ((L a).2.2,dstCov (π₀ a))
    have hz : ContinuousAt Z a₀ := hj.snd.snd.prodMk_nhds (dst_cont hq)
    have hW : ContinuousAt (f ∘ Z) a₀ := he.self_of_nhds.1.continuousAt.comp (f:=Z) hz
    have hc := pair_cont hB hj hq hg hv hW hx hy r
    have ht' : PairValue B p (L a₀) (π₀ a₀) (Q a₀) r (V₀ a₀) ((f ∘ Z) a₀) < 0 := by
      simpa only [Function.comp_apply,Z,hf] using hh
    filter_upwards [hc.eventually (gt_mem_nhds ht'),hz.eventually he] with a ha hb
    exact fun _ ↦ ⟨_,r,hb.2,ha⟩
  have hc : ContinuousAt (fun a ↦ srcCov (π₀ a) (1,V₀ a)) a₀ :=
    (src_cont hq).clm_apply (continuousAt_const.prodMk_nhds hv)
  exact (hc.eventually (isOpen_ne.mem_nhds ht)).mono fun _ ha he ↦ (ha he).elim

theorem Links.around (h : Links B p (L a₀) (π₀ a₀) (Q a₀))
    (hx : (L a₀).1.2 ∈ (chartAt (Vec d) p).target)
    (hy : (L a₀).2.2 ∈ (chartAt (Vec d) p).target)
    (hj : ContinuousAt L a₀) (hq : ContinuousAt π₀ a₀) (hg : ContinuousAt Q a₀) :
    ∀ᶠ a in 𝓝 a₀, Links B p (L a) (π₀ a) (Q a) := by
  have ht : ∀ᶠ a in 𝓝 a₀, ∀ v, gForm B p (L a).1.2 v v = 1 →
      srcCov (π₀ a) (1,v) = 0 → ∃ w r, Flex B p (L a).2.2 (dstCov (π₀ a)) w ∧
        PairValue B p (L a) (π₀ a) (Q a) r v w < 0 := by
    apply hB.eventually_unit hj.fst.snd hx
    intro v hv
    exact Links.continue (L:=L ∘ Prod.fst) (π₀:=π₀ ∘ Prod.fst) (Q:=Q ∘ Prod.fst)
      (V₀:=Prod.snd) (a₀:=(a₀,v)) hB h hx hy (hj.comp continuousAt_fst)
      (hq.comp continuousAt_fst) (hg.comp continuousAt_fst) continuousAt_snd hv
  exact ht.mono fun _ hi v hv ↦ hi v hv.1 hv.2

end Rays

end RobustWave
