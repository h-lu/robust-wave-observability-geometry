module

public import Solution.SpatialRoot

/-! The same implicit branch and the same chart work for all nearby graph points. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {F₁ F₂ : ℝ × X → ℝ} {A₁ A₂ : Finset (ℝ × X → ℝ)} {C₀ : Set (ℝ × X)}
variable {lo hi : ℝ} {x₀ x₁ : X}
  {D₀ D₁ D₂ : X → ℝ} {Q₀ Q₁ : Finset (X → ℝ)}


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Strong.near (h : Strong B p up f z) (hf : ∀ᶠ y in 𝓝 z, SmAt f y) :
    ∀ᶠ y in 𝓝 z, Strong B p up f y := by
  have hc := h.1.fderiv_right (m:=∞) (by simp)
  have he := h.2.2.persist (A₀:=Prod.snd) (a₀:=z) hB h.2.1 continuousAt_snd
    hc.continuousAt (hc.fderiv_right (m:=∞) (by simp)).continuousAt
  filter_upwards [he,hf,target_near h.2.1] with y hy hs ht
  exact ⟨hs,ht,hy⟩

theorem TimeRoot.roofs (h : TimeRoot f t x ρ) (hf : Strong B p True f (t,x))
    (hs : ∀ᶠ z in 𝓝 (t,x), SmAt f z) :
    ∀ᶠ y in 𝓝 x, Roof B p ρ y ∧ f (ρ y,y) = 0 := by
  have ht : Tendsto (rootMap ρ) (𝓝 x) (𝓝 (t,x)) := by
    rw [←h.value]
    exact h.regular.self_of_nhds.1.continuousAt.prodMk_nhds continuousAt_id
  filter_upwards [h.regular.eventually_nhds,ht.eventually (hf.near hB hs),
    ht.eventually h.unique.eventually_nhds] with y hr he hu
  have hy : TimeRoot f (ρ y) y ρ := ⟨rfl,hr,hu⟩
  exact ⟨hy.roof he,hr.self_of_nhds.2⟩

theorem SharpSide.roots (hh : SharpSide B True F₁ (t,x₀))
    (hf : Reg d F₁) (hz : F₁ (t,x₀) = 0) :
    ∃ ϕ : X → ℝ, ϕ x₀=t ∧ (∀ᶠ y in 𝓝 x₀,
      ContMDiffAt (Iₑ d) 𝓘(ℝ,ℝ) ∞ ϕ y ∧ SpatialSide B ϕ y ∧ F₁ (ϕ y,y)=0) ∧
      ∀ᶠ y in 𝓝 (t,x₀), F₁ y=0 → ϕ y.2=y.1 := by
  obtain ⟨p,hp,hg⟩ := hh
  let c := chartAt (Vec d) p
  let f := localField (d:=d) p F₁
  have hx : x₀ ∈ c.source := hp
  have hr : ∀ᶠ z in 𝓝 (t,c x₀), SmAt f z :=
    (target_near (z:=(t,c x₀)) (p:=p) (c.map_source hx)).mono fun _ hy ↦ local_regular hy (hf _)
  have he : f (t,c x₀) = 0 := by
    change F₁ (t,c.symm (c x₀)) = _
    rwa [c.left_inv hx]
  obtain ⟨ρ,hρ⟩ := time_root hr he (hg.2.2.1 trivial)
  have hu := hρ.roofs hB hg hr
  have ha := c.open_source.eventually_mem hx
  refine ⟨ρ ∘ c,hρ.value,?_,?_⟩
  · filter_upwards [(c.continuousAt hx).eventually hu,ha] with y hy hs
    refine ⟨hy.1.1.contMDiffAt.comp y (chart_smooth hs),⟨p,hs,hy.1.congr ?_⟩,?_⟩
    · filter_upwards [c.open_target.eventually_mem (c.map_source hs)] with x hx
      exact congr_arg ρ (c.right_inv hx)
    · have hh' : F₁ (ρ (c y),c.symm (c y)) = 0 := hy.2
      rwa [c.left_inv hs] at hh'
  filter_upwards [(coord_regular (z:=(t,x₀)) hx).continuousAt.eventually hρ.unique,
    continuousAt_snd.eventually ha] with y hy hs
  intro h
  exact hy (by change F₁ (y.1,c.symm (c y.2)) = 0; rw [c.left_inv hs]; exact h)

end Rays

end RobustWave
