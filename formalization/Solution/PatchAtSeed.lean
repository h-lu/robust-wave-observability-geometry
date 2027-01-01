module

public import Solution.LocalPairing

/-! Every point of the compact envelope admits a pair of localized defining functions. -/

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


variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Seed.pair (hw : WeakWall B) (hk : Seed B I R y₀ up K) (hR : IsOpen R) (hr : r ∈ K) :
    ∃ F G, Paired B up (cylinder B I) R K r F G := by
  have h' := hR.mem_nhds (hk.sub hr)
  rcases hk.edge _ hr with hi|⟨p,f,hx,hz,hf,hn⟩
  · refine pair_by_bump (f:=fun _ ↦ 0) (f₀:=fun _ ↦ 0) (mem_chart_source (Vec d) r.2) h'
      contDiff_const le_rfl (Eventually.of_forall fun _ ↦ contDiffAt_const) (.inl hi) ?_
    exact (eventually_eventually_nhds.mpr hi).mono fun _ h _ _ ↦ h
  let z := coord (d:=d) p r
  have ht : z.2 ∈ (chartAt (Vec d) p).target := (chartAt _ p).map_source hx
  obtain ⟨F,hF,hF₀,hh,hs⟩ := hf.strict hz
  obtain ⟨G,hg⟩ := hh.fork hB hw hF ht
  have hg' : ∀ᶠ y in 𝓝 z, SmAt G y :=
    ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds tendsto_id).eventually
      (Filter.Eventually.mono hg fun _ h ↦ h.1)
  refine pair_by_bump hx h' hF hF₀.le hg' (.inr hg) ?_
  have hc := (coord_regular (z:=r) hx).continuousAt
  have hd : ∀ᶠ y in 𝓝 r, y.2 ∈ (chartAt (Vec d) p).source :=
    continuousAt_snd.eventually ((chartAt (Vec d) p).open_source.eventually_mem hx)
  have he : ∀ᶠ y in 𝓝 r, f (coord p y) < 0 → y ∈ (cylinder B I)ᶜ ∪ K := by
    filter_upwards [hc.eventually hn,hd] with y hy hy'
    rw [←decode_coord hy']
    rw [coord_decode (show (coord (d:=d) p y).2 ∈ (chartAt (Vec d) p).target from
      (chartAt _ p).map_source hy')]
    exact hy
  filter_upwards [he.eventually_nhds,hc.eventually hs,hd,
    hc.eventually (hf.1.eventually (by simp))] with y he' hs' hy hr'
  intro hne hle
  have hz' : coord (d:=d) p y ≠ z := by
    intro h
    have ht' := congr_arg (decode (d:=d) p) h
    exact hne (by simpa [z,decode_coord hy,decode_coord hx] using ht')
  have hl := hs' hz' hle
  have hc' := hr'.continuousAt.comp (coord_regular (z:=y) hy).continuousAt
  exact (he'.and (hc'.eventually (gt_mem_nhds hl))).mono fun _ h ↦ h.1 h.2

end Rays

end RobustWave
