module

public import Solution.ChartCost
public import Solution.CoefficientBounds

/-! One uniform exponent works for every chart and every point of either selection region. -/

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


def cost (p : Fuel) (m : ℕ) := Budget.cost (p.μ^m)

theorem high (p : Fuel) (m : ℕ) : 10 ≤ cost p m :=
  Budget.high (pow_nonneg p.pos.le m)

def points (L : ChartBlock B r) (M : Mode (d+1) n) (P₀ : Plan B r) (s : ℝ) (j : ℕ) (p : Fuel) :=
  place L M '' {z | Eligible L M P₀ s j p z}

def reads (L : ChartBlock B r) (M : Mode (d+1) n) (D₀ : P₀.Collection p₀)
    (x : Rays.Site n) (v : ℕ → ℝ) := reading (data L M D₀ v x)

structure Permit (L : ChartBlock B r) (M : Mode (d+1) n) (D₀ : P₀.Collection p₀)
    (m : ℕ) (z : ℝ × X) : Prop where
  small : ‖place L M z‖ ≤ cost p₀ m
  measured : ∀ v ∈ cube ℕ, Budget.Test (p₀.μ^m) (data L M D₀ v) (place L M z)
  controls : Control (cost p₀ m) (reads L M D₀ (place L M z))

def Issued (M : Mode (d+1) n) (D₀ : P₀.Collection p₀) (s : ℝ) (j m : ℕ) :=
  ∀ L ∈ P₀.grid.blocks, ∀ z, Eligible L M P₀ s j p₀ z → Permit L M D₀ m z

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem Issued.site (h : Issued M D₀ s j m) (hL : L ∈ P₀.grid.blocks) :
    Select.Site (cost p₀ m) (points L M P₀ s j p₀) (reads L M D₀) := by
  apply Budget.site (F:=data L M D₀) (pow_nonneg p₀.pos.le m)
  · rintro _ ⟨z,hz,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (h L hL z hz).small
  · rintro _ ⟨z,hz,rfl⟩
    exact (h L hL z hz).controls
  rintro v hv _ ⟨z,hz,rfl⟩
  exact (h L hL z hz).measured v hv

theorem Plot.permit (h : Plot P₀ L R₁ p₁ Y q₀) (D : ∀ i, P₀.Collection (p₁ i))
    (hL : L ∈ P₀.grid.blocks) (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i))
    (ht : Tendsto α R₁.l atTop) :
    ∀ᶠ i in R₁.l, Permit L M (D i) (α i) (Y i) := by
  have hs := Poly.lim (((down_reg L.guide M).continuous.continuousAt.tendsto.comp h.limit).norm)
  obtain ⟨hf,hm⟩ := matching h.course D hL ha
  have hh := (Poly.const R₁ (Screen.charge (d+1) P₀.C.r)).mul hf
  filter_upwards [ha,h.bounds D ha ht,below_rising hs ht,below_rising hh ht,hm,
    below_rising h.course.mu ht] with i hi hd hk hl hc hn
  rw [h.course.scale i] at hk hl hd hn
  have hp := pow_nonneg (p₁ i).pos.le (α i)
  refine ⟨((le_abs_self _).trans hk).trans (Budget.ge hp),hd,?_⟩
  exact Screen.control (G:=fun k ↦ atom L M ((D i).note k) (Y i)) (P:=fun v ↦ data L M (D i) v (place L M (Y i))) hc hp
    (fun v hv ↦ (hd v hv).1) (hi.affine (D i))
    ((D i).count.trans (((le_abs_self _).trans hn).trans (Budget.ge hp)))
    (Budget.price hp ((le_abs_self _).trans hl))

structure Offer (P₀ : Plan B r) where
  p : Fuel
  D : P₀.Collection p
  slow : Slow p

theorem issue (M : Mode (d+1) n) (hs : s < P₀.b) (j : ℕ) :
    ∃ m, ∀ y : Offer P₀, y.p.Good m → Issued M y.D s j m := by
  apply uniform Offer.p Offer.slow
  intro R y h ht
  unfold Issued
  apply P₀.grid.blocks.finite_toSet.eventually_all.mpr
  intro L hL
  apply when_all h.thin
  intro Y ha
  obtain ⟨q,hq⟩ := plot h hs ha
  exact hq.permit (fun i ↦ (y i).D) hL ha ht

end Recovery.Compass.Plan

end RobustWave
