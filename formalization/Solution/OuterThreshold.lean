module

public import Solution.OuterScore
public import Solution.FilteredWave

/-! A uniform exterior collar for the field selected in the central region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]
open Measurement Waves
variable {n j m : ℕ} {M : Mode (d+1) n} {D₀ : P₀.Collection p₀}
  {A : Compass B r} {v₀ : ℕ → ℝ}
local notation "cₐ" => chartAt (Vec (d+1)) A.p
local notation "cₗ" => chartAt (Vec (d+1)) L.guide.p
variable {D : ∀ i, P₀.Collection (p₁ i)} {v₁ : ι → ℕ → ℝ}
  {Y : ι → ℝ × X} {H : ι → Site n} {T : ι → Site (d+1)}
  {α : ι → ℕ}


variable {K K' : Set X}

theorem outer_threshold (hs : s < P₀.b) (hk : IsCompact K') (hi : K' ⊆ interior K) (m : ℕ) :
    ∃ j, ∀ y : Offer P₀, y.p.Good j → ∀ v, Chosen y.D s K m v →
      ∀ z : ℝ × X, z ∈ J s ×ˢ K' ∧ |r z.2| ≤ (y.p.μ^j)⁻¹ →
        1 ≤ y.p.μ^j * score y.D v z := by
  apply uniform Offer.p Offer.slow
  intro R y h ht
  apply when_all h.thin
  intro v hw
  apply when_all h.thin
  intro Z hz
  have hr : Rapid R (fun i ↦ r (Z i).2) := by
    apply rapid_rising ht
    filter_upwards [hz] with i hi
    rw [h.scale i]
    exact hi.2
  obtain ⟨W,hu⟩ := outer_score h hs hk hi (hz.mono fun _ hh ↦ hh.1) hr hw
  filter_upwards [Kit.Survey.paid hu (Eventually.of_forall fun _ ↦ score_nonneg ..) ht] with i hi
  rw [h.scale i] at hi
  exact hi

structure Selected (P₀ : Plan B r) (s : ℝ) (K : Set X) where
  field : Fuel → ℝ × X → ℝ
  m : ℕ
  wide : 2 ≤ m
  column : ∀ p, p.Meets P₀.Available m →
    ∃ D : P₀.Collection p, ∃ v ∈ cube ℕ, field p = D.field v
  paid : ∀ p, p.Meets P₀.Available m → ∀ z ∈ J s ×ˢ K, -(p.μ^m)⁻¹ ≤ r z.2 →
    1 ≤ p.μ^m * size B (field p) (P₀.weight p) z

theorem select (hs : s < P₀.b) (hk : IsClosed K) (hi : K ⊆ interior P₀.I)
    (hc : IsCompact K') (hh : K' ⊆ interior K) :
    Nonempty (P₀.Selected s K') := by
  obtain ⟨m,hm⟩ := selection hs hk hi
  obtain ⟨j,hj⟩ := outer_threshold hs hc hh m
  let k := 2+m+j
  have ha (p : Fuel) : ∃ f, p.Meets P₀.Available k →
      (∃ D : P₀.Collection p, ∃ v ∈ cube ℕ, f = D.field v) ∧
      ∀ z ∈ J s ×ˢ K', -(p.μ^k)⁻¹ ≤ r z.2 → 1 ≤ p.μ^k * size B f (P₀.weight p) z := by
    by_cases hp : p.Meets P₀.Available k
    case neg => exact ⟨0,fun h ↦ (hp h).elim⟩
    obtain ⟨hs,⟨D⟩⟩ := hp.2
    let y : Offer P₀ := ⟨p,D,hs⟩
    obtain ⟨v,hv⟩ := hm y (p.good_down hp.1 (by unfold k; omega))
    refine ⟨D.field v,fun _ ↦ ⟨⟨D,v,hv.cube,rfl⟩,?_⟩⟩
    intro z hz hr
    by_cases hd : z.2 ∈ B.D
    · exact (hv.paid z ⟨hz.1,hd,interior_subset (hh hz.2)⟩).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one (by unfold k; omega))
          (score_nonneg ..))
    have he : |r z.2| ≤ (p.μ^j)⁻¹ := by
      rw [abs_of_neg (P₀.factor.outer _ hd)]
      exact (neg_le.mp hr).trans (inv_anti₀ (pow_pos p.pos _)
        (pow_le_pow_right₀ p.one (by unfold k; omega)))
    exact (hj y (p.good_down hp.1 (by unfold k; omega)) v hv z ⟨hz,he⟩).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one (by unfold k; omega)) (score_nonneg ..))
  choose f hf using ha
  exact ⟨⟨f,k,by unfold k; omega,fun p hp ↦ (hf p hp).1,fun p hp ↦ (hf p hp).2⟩⟩

end Recovery.Compass.Plan

end RobustWave
