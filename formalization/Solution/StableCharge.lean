module

public import Solution.PaidLimit

/-! A limiting paired jet transfers to every nearby trial whose input parameter is critical. -/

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

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {Y₀ : Type*} [TopologicalSpace Y₀] {i₀ : Y₀}
  {π₀ : Y₀ → Jet d} {π₁ : Y₀ → TwoForm (Joint d)} {π₂ : Y₀ → Joint d}
  {h₀ t₁ : Y₀ → ℝ} {v₀ w₀ : Y₀ → Vec d}


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Pass.canCharge (hp : Pass B p (π₂ i₀) (π₀ i₀) (π₁ i₀))
    (hu : up → dstCov (π₀ i₀) (1,0) < 0)
    (hj : ContinuousAt π₂ i₀) (hv : ContinuousAt v₀ i₀)
    (hi : gForm B p (π₂ i₀).1.2 (v₀ i₀) (v₀ i₀) = 1)
    (hh : ContinuousAt h₀ i₀) (ht : ContinuousAt t₁ i₀)
    (hh' : h₀ i₀=0) (ht' : t₁ i₀=0)
    (hq : ContinuousAt π₀ i₀) (hg : ContinuousAt π₁ i₀) :
    ∀ᶠ a in 𝓝 i₀, CanCharge B p up (π₂ a) (v₀ a) (h₀ a) (t₁ a) (π₀ a) (π₁ a) := by
  have h₁ := hp.x
  have h₂ := hp.y
  by_cases hz : srcCov (π₀ i₀) (1,v₀ i₀) = 0
  · obtain ⟨w,c,hw,hneg⟩ := hp.links _ ⟨hi,hz⟩
    obtain ⟨f,hf,he⟩ := hw.extend hB h₂
    let Z := fun a ↦ ((π₂ a).2.2,dstCov (π₀ a))
    have hc : ContinuousAt Z i₀ := hj.snd.snd.prodMk_nhds (dst_cont hq)
    have hv' : ContinuousAt (f ∘ Z) i₀ := he.self_of_nhds.1.continuousAt.comp (f:=Z) hc
    have hh₁ := paid_cont hB hj h₁ h₂ hv hv' hh ht hq hg c
    have hh₂ : paidValue (speedAt B p (π₂ i₀).1 (v₀ i₀) (t₁ i₀))
        (kick B p (π₂ i₀).1.2 (v₀ i₀)) (π₂ i₀).2.2 B p (π₀ i₀) (π₁ i₀) (h₀ i₀)
        c ((f ∘ Z) i₀) < 0 := by
      rw [ht',hh',paid_limit,Function.comp_apply,show f (Z i₀)=w from hf]
      exact hneg
    have hu' : ∀ᶠ a in 𝓝 i₀, up → dstCov (π₀ a) (1,0) < 0 := by
      by_cases h : up
      · exact (((dst_cont hq).clm_apply continuousAt_const).eventually
          (gt_mem_nhds (hu h))).mono fun _ he' _ ↦ he'
      exact Eventually.of_forall fun _ ha ↦ (h ha).elim
    filter_upwards [hc.eventually he,hc.eventually (hp.back.near hB h₂),
      hh₁.eventually (gt_mem_nhds hh₂),hu'] with a ha ho hn hr
    exact fun _ ↦ ⟨ho,hr,_,c,ha.2,hn⟩
  have hc : ContinuousAt (fun a ↦ station (speedAt B p (π₂ a).1 (v₀ a) (t₁ a))
      (π₀ a) (h₀ a) (t₁ a)) i₀ := by
    have ha := hB.gamma_cont hj.fst.snd h₁ hv hv
    unfold station speedAt kick nullV
    fun_prop
  have hn : station (speedAt B p (π₂ i₀).1 (v₀ i₀) (t₁ i₀)) (π₀ i₀) (h₀ i₀) (t₁ i₀) ≠ 0 := by
    simp only [station,speedAt,ht',zero_smul,sub_zero,mul_zero,add_zero]
    exact hz
  exact (hc.eventually (isOpen_ne.mem_nhds hn)).mono fun _ ha he ↦ (ha he).elim

end Rays

end RobustWave
