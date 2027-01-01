module

public import Solution.TwoSides

/-! Select the first nonpositive time, with clipping at the right endpoint. -/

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


structure Hits (A : Finset (ℝ × X → ℝ)) (a b : ℝ) (m : X → ℝ) : Prop where
  cont : ∀ f ∈ A, Continuous f
  interval : ∀ x, m x ∈ Icc a b
  minimal : ∀ f ∈ A, ∀ t ∈ Icc a b, ∀ x, f (t,x) ≤ 0 → m x ≤ t
  attained : ∀ x, m x < b → ∃ f ∈ A, f (m x,x) ≤ 0

omit [MeasurableSpace X]

theorem hits_exists (hle : lo ≤ hi) (hf : ∀ f ∈ A₁, Continuous f) :
    ∃ m, Hits A₁ lo hi m := by
  let U (x : X) := {t ∈ Icc lo hi | t=hi ∨ ∃ f ∈ A₁, f (t,x) ≤ 0}
  have h (x) : ∃ t ∈ U x, IsMinOn id (U x) t := by
    have hc : IsClosed ({s | ∃ f ∈ A₁, f (s,x) ≤ 0}) := by
      rw [show {s | ∃ f ∈ A₁, f (s,x) ≤ 0} =
        ⋃ f ∈ A₁, {s | f (s,x) ≤ 0} by ext; simp]
      exact A₁.finite_toSet.isClosed_biUnion fun f ha ↦ isClosed_le
        ((hf f ha).comp (continuous_id.prodMk continuous_const)) continuous_const
    have hk : IsCompact (U x) := isCompact_Icc.inter_right
      ((isClosed_singleton (x:=hi)).union hc)
    exact hk.exists_isMinOn ⟨hi,right_mem_Icc.mpr hle,Or.inl rfl⟩ continuous_id.continuousOn
  choose m hm ht using h
  refine ⟨m,hf,fun x ↦ (hm x).1,fun f ha t hs x h' ↦ ht x
    (show t ∈ U x from ⟨hs,Or.inr ⟨f,ha,h'⟩⟩),fun x hx ↦ (hm x).2.resolve_left hx.ne⟩

theorem Hits.before (h : Hits A₁ lo hi m) (hf : F₁ ∈ A₁) (hs : lo ≤ t)
    (ht : t < m x₀) : 0 < F₁ (t,x₀) :=
  lt_of_not_ge fun he ↦ ht.not_ge (h.minimal _ hf _ ⟨hs,ht.le.trans (h.interval _).2⟩ _ he)

theorem Hits.nonneg (h : Hits A₁ lo hi m) (hx : lo < m x₀) (hf : F₁ ∈ A₁) :
    0 ≤ F₁ (m x₀,x₀) := by
  by_contra! hn
  have ht : Tendsto (fun s ↦ (s,x₀)) (𝓝[<] m x₀) (𝓝 (m x₀,x₀)) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht',h₁,h₂⟩ := ((ht.eventually ((h.cont _ hf).continuousAt.eventually
    (gt_mem_nhds hn))).and ((eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds hx)).and self_mem_nhdsWithin)).exists
  exact (h.before hf (le_of_lt h₁) h₂).not_ge (le_of_lt ht')

end Rays

end RobustWave
