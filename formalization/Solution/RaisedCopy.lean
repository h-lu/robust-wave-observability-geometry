module

public import Solution.GlancingFork

/-! Global side functions use negative sign for the open region. A constant shift leaves all incidence conditions unchanged. -/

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


def SharpSide (B : Body d X) (up : Prop) (F : ℝ × X → ℝ) (y : ℝ × X) :=
  ∃ p : X, y.2 ∈ (chartAt (Vec d) p).source ∧ Strong B p up (localField p F) (coord p y)

def lowerBy (F G : ℝ × X → ℝ) (e : ℝ) (y : ℝ × X) := vary e F G y - |e|

theorem Strong.shift (hf : Strong B p up f z) (a : ℝ) :
    Strong B p up (fun y ↦ f y - a) z := by
  have he : fderiv ℝ (fun y ↦ f y - a) =ᶠ[𝓝 z] fderiv ℝ f := by
    have h : ContDiffAt ℝ 1 f z := hf.1.of_le (by simp)
    filter_upwards [h.eventually (by simp)] with y hy
    exact ((hy.differentiableAt one_ne_zero).hasFDerivAt.sub_const a).fderiv
  refine ⟨hf.1.sub contDiffAt_const,hf.2.1,?_⟩
  rw [he.eq_of_nhds,he.fderiv_eq]
  exact hf.2.2

theorem Strong.agree (hf : Strong B p up f z) (he : f₀ =ᶠ[𝓝 z] f) :
    Strong B p up f₀ z := by
  refine ⟨hf.1.congr_of_eventuallyEq he,hf.2.1,?_⟩
  rw [he.fderiv_eq,(he.fderiv (𝕜:=ℝ)).fderiv_eq]
  exact hf.2.2

variable [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem lowerBy_reg (hf : Reg d F₁) (hg : Reg d F₂) (e : ℝ) : Reg d (lowerBy F₁ F₂ e) :=
  (hf.add (contMDiff_const.mul hg)).sub contMDiff_const

theorem Fork.transfer (hh : Fork B p up (coord p r) f f₀)
    (hr : r.2 ∈ (chartAt (Vec d) p).source)
    (hf : F₁ =ᶠ[𝓝 r] f ∘ coord p) (hg : F₂ =ᶠ[𝓝 r] f₀ ∘ coord p) :
    ∀ᶠ a in 𝓝 ((0:ℝ),r), a.1 ≠ 0 → a.1*F₂ a.2 ≤ 0 →
      SharpSide B up (lowerBy F₁ F₂ a.1) a.2 := by
  have hc : ContinuousAt (fun a : ℝ × ℝ × X ↦ (a.1,coord (d:=d) p a.2)) (0,r) :=
    continuousAt_fst.prodMk_nhds ((coord_regular (z:=r) hr).continuousAt.tendsto.comp (continuousAt_snd (p:=((0:ℝ),r))).tendsto)
  filter_upwards [hc.eventually hh,continuousAt_snd.eventually hg.eventuallyEq_nhds,
    continuousAt_snd.eventually hf.eventuallyEq_nhds,
    continuousAt_snd.snd.eventually ((chartAt (Vec d) p).open_source.eventually_mem hr)]
    with a ha hg' hf' hs
  intro hn hm
  rw [hg'.eq_of_nhds] at hm
  have ht : (coord (d:=d) p a.2).2 ∈ (chartAt (Vec d) p).target := (chartAt _ p).map_source hs
  have hd := (decode_regular (z:=coord p a.2) ht).continuousAt.tendsto
  rw [decode_coord hs] at hd
  refine ⟨p,hs,((ha.2 hn hm).shift |a.1|).agree ?_⟩
  filter_upwards [hd.eventually hf',hd.eventually hg',target_near ht] with z hz hz' ht'
  change F₁ (decode p z) + a.1*F₂ (decode p z) - |a.1| = _
  rw [hz,hz',Function.comp_apply,Function.comp_apply,coord_decode ht']
  rfl

end Rays

end RobustWave
