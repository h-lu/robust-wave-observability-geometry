module

public import Solution.FirstLevel

/-! Continuity at physical points follows from compactness before the first hit and a strict crossing just after it. -/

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


omit [MeasurableSpace X] in
theorem Hits.lower (h : Hits A₁ lo hi m) (hl : t < m x₀) :
    ∀ᶠ y in 𝓝 x₀, t < m y := by
  have ht : ∀ᶠ y in 𝓝 x₀, ∀ f ∈ A₁, ∀ s ∈ Icc lo t, 0 < f (s,y) := by
    apply A₁.finite_toSet.eventually_all.mpr
    intro f hf
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact ((h.cont f hf).comp continuous_swap).continuousAt.eventually
      (lt_mem_nhds (h.before hf hs.1 (hs.2.trans_lt hl)))
  filter_upwards [ht] with y hy
  by_contra! hn
  obtain ⟨f,hf,he⟩ := h.attained y (hn.trans_lt (hl.trans_le (h.interval _).2))
  exact (hy f hf _ ⟨(h.interval y).1,hn⟩).not_ge he

theorem SharpSide.down (h : SharpSide B True F₁ (t,x₀)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), F₁ (t+s,x₀) < F₁ (t,x₀) := by
  obtain ⟨p,hp,hf,_,hh⟩ := h
  let z := coord (d:=d) p (t,x₀)
  let f := localField (d:=d) p F₁
  have hn : 0 < fderiv ℝ (-f) z (1,0) := by
    rw [fderiv_neg,neg_apply,neg_pos]
    exact hh.1 trivial
  have hl := ray_increases (hf.differentiableAt (by simp)).neg hn
  have hs : x₀ ∈ (chartAt (Vec d) p).source := hp
  simpa [z,f,coord,localField,(chartAt _ p).left_inv hs] using hl

theorem Hits.upper (h : Hits A₁ lo hi m) (hs : Sides B True (Icc lo hi) R r A₁)
    (hx : x₀ ∈ B.D) (ht : m x₀ < t) : ∀ᶠ y in 𝓝 x₀, m y < t := by
  by_cases hh : hi < t
  · exact Eventually.of_forall fun y ↦ (h.interval y).2.trans_lt hh
  have hhi := ht.trans_le (le_of_not_gt hh)
  suffices ∃ s ∈ Icc lo hi, s < t ∧ Below A₁ (s,x₀) by
    obtain ⟨s,hs',hs'',f,hf,hn⟩ := this
    have hc := ((h.cont _ hf).comp (continuous_const (y:=s) |>.prodMk continuous_id))
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    exact (h.minimal _ hf s hs' y (le_of_lt hy)).trans_lt hs''
  by_cases hp : Below A₁ (m x₀,x₀)
  · exact ⟨_,h.interval _,ht,hp⟩
  obtain ⟨f,hf,he⟩ := h.attained x₀ hhi
  have hz : ∀ g ∈ A₁, 0 ≤ g (m x₀,x₀) :=
    fun g hg ↦ le_of_not_gt fun hu ↦ hp ⟨_,hg,hu⟩
  have hd := (hs.regular _ hf (m x₀,x₀) ⟨h.interval _,hx⟩ (he.antisymm (hz f hf)) hz).down
  obtain ⟨s,hs',hs₀,hs₁⟩ := (hd.and (Eventually.and self_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr ht))))).exists
  have ha : 0 < s := hs₀
  have hb : m x₀ + s < t := by have : s<t-m x₀ := hs₁; linarith
  exact ⟨_,⟨(h.interval x₀).1.trans (le_add_of_nonneg_right ha.le),
    hb.le.trans (le_of_not_gt hh)⟩,hb,f,hf,hs'.trans_le he⟩

theorem Hits.contAt (h : Hits A₁ lo hi m) (hs : Sides B True (Icc lo hi) R r A₁)
    (hx : x₀ ∈ B.D) : ContinuousAt m x₀ :=
  tendsto_order.mpr ⟨fun _ ↦ h.lower,fun _ ↦ h.upper hs hx⟩

end Rays

end RobustWave
