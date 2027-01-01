module

public import Solution.StationaryCore
public import Solution.ShiftBounds

/-! Restoring exactly the coefficient N² with a uniform positive exponential rate. -/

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
variable {o : X} {E : Set (ℝ × X)} {G₀ : Front B b₀ E o True}
variable (D₀ : Layout G₀ r)

variable [SecondCountableTopology X] [BorelSpace X]

theorem exact_supply (P₀ : Plan B r) (j : ℕ) :
    ∃ c N₀ : ℝ, 0 < c ∧ ∀ N : ℝ, N₀ ≤ N →
      ∃ p : Fuel, p.N^2 + 1 = N^2 ∧ p.μ⁻¹ ≤ exp (-c*N) ∧ p.Meets P₀.Available j := by
  obtain ⟨_,b,_,hb,hs⟩ := P₀.supply j
  obtain ⟨L,hL⟩ := eventually_atTop.1 hs
  refine ⟨b/2,max 2 (2*L),half_pos hb,fun N hN ↦ ?_⟩
  obtain ⟨hn,h⟩ := max_le_iff.mp hN
  have hnn : 4 ≤ N^2 := by nlinarith
  have he := Real.sq_sqrt (show 0 ≤ N^2-1 by linarith)
  have hx : N/2 ≤ √(N^2-1) := by nlinarith [Real.sqrt_nonneg (N^2-1)]
  obtain ⟨p,hp,_,hm,hg,ha⟩ := hL (√(N^2-1)) (by linarith)
  refine ⟨p,by rw [hp,he]; ring,?_,hg,ha⟩
  rw [hm,←Real.exp_neg,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hx hb.le]

theorem massive (G₀ : Front B b₀ E o True) (hB : Admissible B) (hr : Factor B r) (hb : 0 < b₀)
    (ho : o ∈ B.D) (hI : Disjoint E (Prod.snd ⁻¹' I)) (k : ℕ) :
    Massive B b₀ I B.D k := by
  obtain ⟨D₀⟩ := layout G₀ hB hr hb
  obtain ⟨Q,hf,S,n,hs⟩ := Anchor.arranged_family hB hr D₀.steady D₀.fades
  let σ := (G₀.top-b₀)/2
  have hσ : 0 < σ := half_pos (sub_pos.mpr G₀.longer)
  have ht : b₀ + σ < G₀.top := by dsimp [σ]; linarith [G₀.longer]
  obtain ⟨m,hm⟩ := S.uniform hf ht k
  obtain ⟨c,N₀,hc,h⟩ := D₀.P.exact_supply (max n m)
  refine ⟨c,N₀,σ,hc,hσ,fun N hN ↦ ?_⟩
  obtain ⟨p,hp,he,hg⟩ := h N hN
  have ha := hs p (p.relax hg (le_max_left ..))
  have hd := hm p (p.relax hg (le_max_right ..))
  refine ⟨S.potential p,S.wave p,
    S.invisible ha hf ht (add_pos hb hσ) ho (hI.mono_right fun _ hx ↦ hx.2),?_,?_⟩
  · have heq : (fun z ↦ S.potential p z - N^2) = S.shift p := by
      funext z
      rw [Corridor.potential,law_eval,Pi.add_apply,massField,hp]
      ring
    rw [heq]
    exact fun j hj t h₁ x h₂ ↦ (hd j hj t h₁ x h₂).trans he
  exact fun _ hq ↦ (hq.2.2 hq.2.1).elim

end Recovery.Compass.Plan

end RobustWave
