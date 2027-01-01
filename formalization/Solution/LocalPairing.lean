module

public import Solution.RaisedCopy

/-! Localize each upper test and its perturbation to a single compact patch. -/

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


def ForCopies (B : Body d X) (up : Prop) (F G : ℝ × X → ℝ) (y : ℝ × X) :=
  ∀ᶠ a in 𝓝 ((0:ℝ),y), a.1 ≠ 0 → a.1*G a.2 ≤ 0 →
    SharpSide B up (lowerBy F G a.1) a.2

structure Paired (B : Body d X) (up : Prop) (C R K : Set (ℝ × X)) (r : ℝ × X)
    (F G : ℝ × X → ℝ) : Prop where
  first : Reg d F
  second : Reg d G
  covers : F r ≤ 0
  localize : ∀ y ∈ C, F y ≤ 0 → y ∈ R ∧ (Cᶜ ∪ K ∈ 𝓝 y ∨ ForCopies B up F G y)

variable [T2Space X] [IsManifold (Iₑ d) ∞ X]

theorem pair_by_bump (hx : r.2 ∈ (chartAt (Vec d) p).source) (hr : R ∈ 𝓝 r)
    (hf : Sm f) (hc : f (coord p r) ≤ 0)
    (hg : ∀ᶠ z in 𝓝 (coord p r), SmAt f₀ z)
    (ht : C₀ᶜ ∪ K ∈ 𝓝 r ∨ Fork B p up (coord p r) f f₀)
    (he : ∀ᶠ y in 𝓝 r, y ≠ r → f (coord p y) ≤ 0 → C₀ᶜ ∪ K ∈ 𝓝 y) :
    ∃ F G, Paired B up C₀ R K r F G := by
  have hs := (coord_regular (z:=r) hx).continuousAt.eventually hg
  have hu : ∀ᶠ y in 𝓝 r, y ∈ R ∧ y.2 ∈ (chartAt (Vec d) p).source ∧ SmAt f₀ (coord p y) ∧
      (y ≠ r → f (coord p y) ≤ 0 → C₀ᶜ ∪ K ∈ 𝓝 y) :=
    Eventually.and hr ((continuousAt_snd.eventually
      ((chartAt (Vec d) p).open_source.eventually_mem hx)).and (hs.and he))
  obtain ⟨χ,hχ⟩ := bump_at (d:=d) hu
  let F := fun y ↦ χ y * f (coord p y) + (1 - χ y)
  let G := fun y ↦ χ y * f₀ (coord p y)
  have hf' : F =ᶠ[𝓝 r] f ∘ coord p := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp [F,hy]
  have hg' : G =ᶠ[𝓝 r] f₀ ∘ coord p := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp [G,hy]
  refine ⟨F,G,(bump_cut χ (f:=f ∘ coord p) (fun _ h ↦ coord_regular_comp
    (hχ _ h).2.1 hf.contDiffAt)).add (contMDiff_const.sub χ.contMDiff),
    bump_cut χ (f:=f₀ ∘ coord p) (fun _ h ↦ coord_regular_comp (hχ _ h).2.1 (hχ _ h).2.2.1),
    hf'.eq_of_nhds.trans_le hc,?_⟩
  intro y _ hy
  have hp : 0 < χ y := χ.nonneg.lt_of_ne (by intro he; norm_num [F,←he] at hy)
  have hi := hχ y (bump_support hp.ne')
  refine ⟨hi.1,?_⟩
  by_cases hz : y=r
  · subst y
    exact ht.imp_right (fun h ↦ h.transfer hx hf' hg')
  left
  apply hi.2.2.2 hz
  by_contra! h
  exact (add_pos_of_pos_of_nonneg (mul_pos hp h) (sub_nonneg.mpr χ.le_one)).not_ge hy

end Rays

end RobustWave
