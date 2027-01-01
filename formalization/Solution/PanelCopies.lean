module

public import Solution.PatchAtSeed

/-! On a compact cylinder the two copies preserve localization and make every new active zero transverse. -/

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


def Panels (B : Body d X) (up : Prop) (C R K : Set (ℝ × X)) (A : Finset (ℝ × X → ℝ)) :=
  ∀ f ∈ A, Reg d f ∧ ∀ y ∈ C, f y ≤ 0 → y ∈ R ∧
    (y ∉ K → (∀ g ∈ A, f y ≤ g y) → SharpSide B up f y)

def Below (A : Finset (ℝ × X → ℝ)) (y : ℝ × X) := ∃ f ∈ A, f y < 0

theorem Paired.uniform (h : Paired B up C₀ R K r F₁ F₂)
    (hc : IsCompact C₀) (hR : IsOpen R) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ y ∈ C₀, e ≠ 0 → lowerBy F₁ F₂ e y ≤ 0 →
      y ∈ R ∧ (y ∉ K → e*F₂ y ≤ 0 → SharpSide B up (lowerBy F₁ F₂ e) y) := by
  have hl : Continuous (fun a : ℝ × ℝ × X ↦ lowerBy F₁ F₂ a.1 a.2) :=
    ((h.first.continuous.comp continuous_snd).add
      (continuous_fst.mul (h.second.continuous.comp continuous_snd))).sub continuous_fst.abs
  have ht : ∀ᶠ e in 𝓝 (0:ℝ), ∀ y ∈ C₀, y ∈ C₀ → e ≠ 0 → lowerBy F₁ F₂ e y ≤ 0 →
      y ∈ R ∧ (y ∉ K → e*F₂ y ≤ 0 → SharpSide B up (lowerBy F₁ F₂ e) y) := by
    apply hc.eventually_forall_of_forall_eventually
    intro y hy
    by_cases hf : F₁ y ≤ 0
    · obtain ⟨hr,hh⟩ := h.localize y hy hf
      have hs := hR.eventually_mem hr
      rcases hh with hp|hp
      · filter_upwards [continuousAt_snd.eventually hs,continuousAt_snd.eventually hp]
          with a hr' hh'
        exact fun ha _ _ ↦ ⟨hr',fun hn ↦ (hn (hh'.resolve_left (fun h ↦ h ha))).elim⟩
      filter_upwards [continuousAt_snd.eventually hs,hp] with a hr' hp'
      exact fun _ he _ ↦ ⟨hr',fun _ ↦ hp' he⟩
    have hp : 0 < lowerBy F₁ F₂ 0 y := by simpa [lowerBy,vary] using lt_of_not_ge hf
    filter_upwards [(hl.continuousAt (x:=((0:ℝ),y))).eventually (lt_mem_nhds hp)] with a ha
    exact fun _ _ hm ↦ (not_lt.mpr hm ha).elim
  exact ht.mono fun _ he y hy ↦ he y hy hy

theorem Paired.panels (h : Paired B up C₀ R K r F₁ F₂)
    (hc : IsCompact C₀) (hR : IsOpen R) :
    ∃ A, Panels B up C₀ R K A ∧ Below A r := by
  classical
  have he := h.uniform hc hR
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  obtain ⟨e,⟨hp,hm⟩,he'⟩ := (((he.and (hn.eventually he)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))).and self_mem_nhdsWithin).exists
  have hpos : 0 < e := he'
  let f := lowerBy F₁ F₂ e
  let g := lowerBy F₁ F₂ (-e)
  refine ⟨{f,g},?_,?_⟩
  · intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · refine ⟨lowerBy_reg h.first h.second _,fun y hy hx ↦ ?_⟩
      obtain ⟨hr,hh⟩ := hp y hy hpos.ne' hx
      refine ⟨hr,fun hk hmin ↦ hh hk ?_⟩
      have hs := hmin g (by simp)
      simp only [f,g,lowerBy,vary,abs_neg,neg_mul] at hs
      linarith
    refine ⟨lowerBy_reg h.first h.second _,fun y hy hx ↦ ?_⟩
    obtain ⟨hr,hh⟩ := hm y hy (neg_ne_zero.mpr hpos.ne') hx
    refine ⟨hr,fun hk hmin ↦ hh hk ?_⟩
    have hs := hmin f (by simp)
    simp only [f,g,lowerBy,vary,abs_neg,neg_mul] at hs
    change -e * F₂ y ≤ 0
    rw [neg_mul]
    linarith
  by_cases hh : f r < 0
  · exact ⟨f,by simp,hh⟩
  refine ⟨g,by simp,?_⟩
  simp only [f,g,lowerBy,vary,abs_neg,neg_mul,abs_of_pos hpos] at hh ⊢
  linarith [h.covers]

end Rays

end RobustWave
