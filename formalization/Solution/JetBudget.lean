module

public import Solution.SignalBudget

/-! Local screen control including the wall quotient and the interior inverse-power loss. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {D : Modes hB 1} {T M N t : ℝ}
variable (D : Modes hB 1) (Y : Atlas B) (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p
open Select
variable {D Y A} {C : Pencil (d+1)} {Z : Fin k → Column D M T}
  {H K L l s δ : ℝ}


structure Fitted (C : Pencil (d+1)) (s : ℝ) : Prop where
  unit : C.l = 1
  null : C.N = 0
  pos : 0 < s
  small : Screen.charge (d+1) C.r * s ≤ 1/104

theorem Settled.full (h : A.Settled C s H δ N l y) (hC : Fitted C s) (hδ : 0 < δ)
    (hy : A.Point y) (hq : (cₐ).symm y ∈ B.D) (hr : A.R y ≠ 0) (hl : l ≠ 0)
    (hs : Reaches D Y A Z K N t y) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hc : K*(1+(|A.R y|^15)⁻¹)*H ≤ L)
    (he : ∀ i, k * (L * |errAll D Y A N t y (Z i)|) ≤ δ) :
    Screen.Matches (idSpace (d+1)) C (synth fun i ↦ allJet D Y A N t l y (Z i)) L s := by
  obtain ⟨x,hx⟩ := h
  refine ⟨hC.unit,hC.null,hL,hC.pos.le,hC.small,fun i ↦ ?_⟩
  apply (A.allMeter y).solve N l (hs.2 hr)
    (fun i ↦ all_signal D Y A N t l y hy hq hl (Z i)) (by positivity) hc he hδ.le
    ((A.trial C i x).test l y)
  · exact (le_max_left _ _).trans (hx 0 (by simpa using hδ.le) i).1
  intro a ha
  rw [Tune.read_eq _ _ _ _ _ _ hl]
  exact (hx a ha i).2.1

theorem Settled.face (h : A.Settled C s H δ N l y) (hC : Fitted C s) (hδ : 0 < δ)
    (hy : A.ready y) (hq : (cₐ).symm y ∈ B.D) (hr : A.R y = 0) (hl : l ≠ 0)
    (hs : Reaches D Y A Z K N t y) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hc : K*H ≤ L) (he : ∀ i, k * (L * |errFace D Y A N t y (Z i)|) ≤ δ) :
    Screen.Matches (n:=d) A.U.axis.axes C (synth fun i ↦ faceJet D Y A N t l y (Z i)) L s := by
  obtain ⟨x,hx⟩ := h
  refine ⟨hC.unit,hC.null,hL,hC.pos.le,hC.small,fun i ↦ ?_⟩
  apply (hy.atPoint.wallMeter hr).solve N l (hs.1 hr)
    (fun i ↦ face_signal D Y A N t l y hy hq hr hl (Z i)) hK hc he hδ.le
    ((A.trial C i x).test l y)
  · exact (le_max_right _ _).trans (hx 0 (by simpa using hδ.le) i).1
  intro a ha
  rw [Tune.read_eq _ _ _ _ _ _ hl]
  exact (hx a ha i).2.2

end Recovery.Compass

end RobustWave
