module

public import Solution.ChartFoot

/-! The wall estimate extends over a polynomial strip, and the bulk estimate covers its complement. -/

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


variable {K : Set X}

theorem wall_threshold (hs : s < P₀.b) (hk : IsClosed K) (hi : K ⊆ interior P₀.I) (w : ℕ) :
    ∃ j, ∀ y : Offer P₀, y.p.Good j → ∀ v, Won .wall y.D s 0 w v →
      ∀ z : ℝ × X, z ∈ focus B s K ∧ |r z.2| ≤ (y.p.μ^j)⁻¹ →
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
  obtain ⟨W,hu⟩ := wall_unit h hs hk hi (hz.mono fun _ hh ↦ hh.1) hr hw
  filter_upwards [Kit.Survey.paid hu (Eventually.of_forall fun _ ↦ score_nonneg ..) ht] with i hi
  rw [h.scale i] at hi
  exact hi

theorem bulk_threshold (hs : s < P₀.b) (hk : IsClosed K) (hi : K ⊆ interior P₀.I)
    (j m : ℕ) :
    ∃ k, ∀ y : Offer P₀, y.p.Good k → ∀ v, Won .bulk y.D s j m v →
      ∀ z : ℝ × X, z ∈ focus B s K ∧ 1 ≤ y.p.μ^j * r z.2 →
        1 ≤ y.p.μ^k * score y.D v z := by
  apply uniform Offer.p Offer.slow
  intro R y h ht
  apply when_all h.thin
  intro v hw
  apply when_all h.thin
  intro Z hz
  obtain ⟨L,hL,q,_,_,hp⟩ := center h hs hk (hz.mono fun _ hh ↦ hh.1)
  have ha : ∀ᶠ i in R.l, Eligible L .bulk P₀ s j (y i).p (Z i) := by
    filter_upwards [hz,hp.mem] with i hu hm
    exact ⟨hu.1.1,⟨⟨(neg_le_neg hs.le).trans hu.1.1.1,hu.1.1.2.trans hs.le⟩,hm.1,hm.2,
      interior_subset (hi hu.1.2.2)⟩,by simp [Mode.flag],fun _ ↦ hu.2⟩
  obtain ⟨W,hu⟩ := score_unit h hs hL hw ha
  filter_upwards [Kit.Survey.paid hu (Eventually.of_forall fun _ ↦ score_nonneg ..) ht] with i hi
  rw [h.scale i] at hi
  exact hi

structure Chosen (D₀ : P₀.Collection p₀) (s : ℝ) (K : Set X) (k : ℕ) (v : ℕ → ℝ) : Prop where
  cube : v ∈ Select.cube ℕ
  paid : ∀ z ∈ focus B s K, 1 ≤ p₀.μ^k * score D₀ v z

theorem selection (hs : s < P₀.b) (hk : IsClosed K) (hi : K ⊆ interior P₀.I) :
    ∃ k, ∀ y : Offer P₀, y.p.Good k → ∃ v, Chosen y.D s K k v := by
  obtain ⟨w,hw⟩ := issue .wall hs 0
  obtain ⟨j,hj⟩ := wall_threshold hs hk hi w
  obtain ⟨m,hm⟩ := issue .bulk hs j
  obtain ⟨k,hk'⟩ := bulk_threshold hs hk hi j m
  refine ⟨w+j+m+k,?_⟩
  intro y hg
  obtain ⟨v,ha,hb⟩ := choose (hw y (y.p.good_down hg (by omega))) (hm y (y.p.good_down hg (by omega)))
  refine ⟨v,ha.mem,?_⟩
  intro z hz
  rcases le_or_gt |r z.2| (y.p.μ^j)⁻¹ with hr|hr
  · exact (hj y (y.p.good_down hg (by omega)) v ha z ⟨hz,hr⟩).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ y.p.one (by omega)) (score_nonneg ..))
  rw [abs_of_nonneg (P₀.factor.nonnegative hz.2.1),inv_lt_iff_one_lt_mul₀ (pow_pos y.p.pos _),
    mul_comm] at hr
  exact (hk' y (y.p.good_down hg (by omega)) v hb z ⟨hz,hr.le⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ y.p.one (by omega)) (score_nonneg ..))

end Recovery.Compass.Plan

end RobustWave
