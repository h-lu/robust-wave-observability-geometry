module

public import Solution.TransverseTilt

/-! Continuation of a good direction and of its wall sign under perturbations of the point and jet. -/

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

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}


variable {Y : Type*} [TopologicalSpace Y] {a₀ : Y}
  {A₀ : Y → Vec d} {V₁ : Y → Vec d} {L₁ : Y → Cov d} {H₁ : Y → TwoForm (Site d)}

theorem time_near (ht : up → L₁ a₀ (1,0) < 0) (hl : ContinuousAt L₁ a₀) :
    ∀ᶠ y in 𝓝 a₀, up → L₁ y (1,0) < 0 := by
  by_cases hu : up
  · exact ((hl.clm_apply continuousAt_const).eventually (gt_mem_nhds (ht hu))).mono fun _ h _ ↦ h
  exact Eventually.of_forall fun _ h ↦ (hu h).elim

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem GoodDir.persist (hg : GoodDir B p (A₀ a₀) (L₁ a₀) (H₁ a₀) v)
    (hx : A₀ a₀ ∈ (chartAt (Vec d) p).target)
    (ha : ContinuousAt A₀ a₀) (hl : ContinuousAt L₁ a₀)
    (hh : ContinuousAt H₁ a₀) :
    ∃ V : Y → Vec d, V a₀ = v ∧ ContinuousAt V a₀ ∧
      ∀ᶠ a in 𝓝 a₀, GoodDir B p (A₀ a) (L₁ a) (H₁ a) (V a) := by
  obtain ⟨f,hf,he⟩ := hg.1.field hB hx
  let V := fun y ↦ f (A₀ y,L₁ y)
  have hv : ContinuousAt V a₀ := he.self_of_nhds.1.continuousAt.comp
    (f:=fun a ↦ (A₀ a,L₁ a)) (ha.prodMk_nhds hl)
  have hg' : GoodDir B p (A₀ a₀) (L₁ a₀) (H₁ a₀) (V a₀) := by rwa [show V a₀=v from hf]
  refine ⟨V,hf,hv,?_⟩
  filter_upwards [(ha.prodMk_nhds hl).eventually he,hg'.near hB hx ha hl hh hv] with a ha' hh'
  exact hh' ha'.2

theorem Boundary.sign_near (hb : Boundary B p ρ (A₀ a₀))
    (hn : 0 < L₁ a₀ (0,unitOut B p ρ (A₀ a₀)))
    (ha : ContinuousAt A₀ a₀) (hl : ContinuousAt L₁ a₀) :
    ∀ᶠ a in 𝓝 a₀, 0 < L₁ a (0,unitOut B p ρ (A₀ a)) := by
  have h := hB.unit_reg hb.1 hb.2.1.contDiffAt hb.2.2.2.1
  exact (hl.clm_apply (continuousAt_const.prodMk_nhds (h.continuousAt.comp ha))).eventually
    (lt_mem_nhds hn)

theorem Crosses.persist (hg : Crosses B p (A₀ a₀) (L₁ a₀) (V₁ a₀))
    (hx : A₀ a₀ ∈ (chartAt (Vec d) p).target)
    (ha : ContinuousAt A₀ a₀) (hl : ContinuousAt L₁ a₀) (hv : ContinuousAt V₁ a₀) :
    ∀ᶠ a in 𝓝 a₀, Crosses B p (A₀ a) (L₁ a) (V₁ a) := by
  by_cases hw : (chartAt (Vec d) p).symm (A₀ a₀) ∈ frontier B.D
  · obtain ⟨ρ,hρ,hn,hv'⟩ := hg hw
    have hc := (hρ.2.1.continuous_fderiv (by simp)).continuousAt.comp ha
    filter_upwards [hρ.sign_near hB hn ha hl,ha.eventually (hρ.near_wall hB),
      (hc.clm_apply hv).eventually (isOpen_ne.mem_nhds hv')] with a hp hb hh
    exact fun h ↦ ⟨ρ,hb h,hp,hh⟩
  filter_upwards [((chartAt _ p).symm.continuousAt hx |>.comp ha).eventually
    (isClosed_frontier.isOpen_compl.eventually_mem hw)] with a hh
  exact fun h ↦ (hh h).elim

theorem Pierces.persist (hg : Pierces B p up (A₀ a₀) (L₁ a₀) (H₁ a₀))
    (hx : A₀ a₀ ∈ (chartAt (Vec d) p).target)
    (ha : ContinuousAt A₀ a₀) (hl : ContinuousAt L₁ a₀) (hh : ContinuousAt H₁ a₀) :
    ∀ᶠ a in 𝓝 a₀, Pierces B p up (A₀ a) (L₁ a) (H₁ a) := by
  obtain ⟨ht,v,hv,hc⟩ := hg
  obtain ⟨V,he,hh',hg⟩ := hv.persist hB hx ha hl hh
  rw [←he] at hc
  filter_upwards [time_near ht hl,hg,hc.persist hB hx ha hl hh'] with a ha' hb hc'
  exact ⟨ha',V a,hb,hc'⟩

end Rays

end RobustWave
