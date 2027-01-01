module

public import Solution.TestPair

/-! Joint openness of the full paired test by compactness of the initial unit directions. -/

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



variable {A : Type*} [TopologicalSpace A] {a₀ : A} {P : A → Jet d} {J₀ : A → Joint d}
    {G₀ : A → TwoForm (Joint d)} {V₀ W₀ : A → Vec d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Pass.local_link (h : Pass B p (J₀ a₀) (P a₀) (G₀ a₀))
    (hj : ContinuousAt J₀ a₀) (hP : ContinuousAt P a₀)
    (hG : ContinuousAt G₀ a₀) (hV : ContinuousAt V₀ a₀)
    (hv : gForm B p (J₀ a₀).1.2 (V₀ a₀) (V₀ a₀) = 1) :
    ∀ᶠ a in 𝓝 a₀, srcCov (P a) (1,V₀ a) = 0 →
      ∃ w r, Flex B p (J₀ a).2.2 (dstCov (P a)) w ∧
        PairValue B p (J₀ a) (P a) (G₀ a) r (V₀ a) w < 0 := by
  by_cases ht : srcCov (P a₀) (1,V₀ a₀) = 0
  · obtain ⟨w,r,hw,hh⟩ := h.links _ ⟨hv,ht⟩
    obtain ⟨f,hf,he⟩ := hw.extend hB h.y
    let Z := fun a ↦ ((J₀ a).2.2,dstCov (P a))
    have hz : ContinuousAt Z a₀ := hj.snd.snd.prodMk_nhds (dst_cont hP)
    have hW : ContinuousAt (f ∘ Z) a₀ := he.self_of_nhds.1.continuousAt.comp (f:=Z) hz
    have hc := pair_cont hB hj hP hG hV hW h.x h.y r
    have ht' : PairValue B p (J₀ a₀) (P a₀) (G₀ a₀) r (V₀ a₀) ((f ∘ Z) a₀) < 0 := by
      simpa only [Function.comp_apply,Z,hf] using hh
    filter_upwards [hc.eventually (gt_mem_nhds ht'),hz.eventually he] with a ha hb
    exact fun _ ↦ ⟨_,r,hb.2,ha⟩
  have hc : ContinuousAt (fun a ↦ srcCov (P a) (1,V₀ a)) a₀ :=
    (src_cont hP).clm_apply (continuousAt_const.prodMk_nhds hV)
  exact (hc.eventually (isOpen_ne.mem_nhds ht)).mono fun _ ha he ↦ (ha he).elim

theorem Pass.around (h : Pass B p (J₀ a₀) (P a₀) (G₀ a₀))
    (hj : ContinuousAt J₀ a₀) (hP : ContinuousAt P a₀) (hG : ContinuousAt G₀ a₀) :
    ∀ᶠ a in 𝓝 a₀, Pass B p (J₀ a) (P a) (G₀ a) := by
  have ht : ∀ᶠ a in 𝓝 a₀, ∀ v, gForm B p (J₀ a).1.2 v v = 1 →
      srcCov (P a) (1,v) = 0 → ∃ w r, Flex B p (J₀ a).2.2 (dstCov (P a)) w ∧
        PairValue B p (J₀ a) (P a) (G₀ a) r v w < 0 := by
    apply hB.eventually_unit hj.fst.snd h.x
    intro v hv
    let a := (a₀,v)
    exact Pass.local_link (J₀:=J₀ ∘ Prod.fst) (P:=P ∘ Prod.fst) (G₀:=G₀ ∘ Prod.fst)
      (V₀:=Prod.snd) (a₀:=a) hB h (hj.comp continuousAt_fst) (hP.comp continuousAt_fst)
        (hG.comp continuousAt_fst) continuousAt_snd hv
  filter_upwards [ht,hj.fst.snd.eventually ((chartAt (Vec d) p).open_target.eventually_mem h.x),
    hj.snd.snd.eventually ((chartAt (Vec d) p).open_target.eventually_mem h.y),
    (src_cont hP).eventually (isOpen_ne.mem_nhds h.live),
    (hj.fst.snd.prodMk_nhds (src_cont hP)).eventually (h.front.near hB h.x),
    (hj.snd.snd.prodMk_nhds (dst_cont hP)).eventually (h.back.near hB h.y)]
    with a ha hx hy hn hf hb
  exact ⟨hx,hy,hn,hf,hb,fun v hv ↦ ha v hv.1 hv.2⟩

end Rays

end RobustWave
