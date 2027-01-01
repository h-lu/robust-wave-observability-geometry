module

public import Solution.SignalAcceleration

/-! Concrete wave and quotient measurements with their respective scalar errors. -/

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


variable (N t l : ℝ) (y : Vec (d+1))

def allDirs := spanDirs A.U (LinearIsometry.id : V →ₗᵢ[ℝ] V)
def allMeter := standardSensor A.allDirs y A.P

def allJet (C : Column D M T) := A.U.full.sample l (l⁻¹^2) (localField A.p (C.wave Y N)) (t,y)
def faceJet (C : Column D M T) := A.U.face.sample l (l⁻¹^2)
  (localField A.p (C.part Y A.factor N)) (t,y)
def errAll (C : Column D M T) := -page A.p (C.source Y N) t y
def errFace (C : Column D M T) := δ (A.normal y) (page A.p (C.source Y N) t) y

theorem all_signal (hy : A.Point y) (hq : (cₐ).symm y ∈ B.D) (hl : l ≠ 0) (C : Column D M T) :
    ∃ s, (A.allMeter y).input s = fullRow D Y A C N t y ∧
      allJet D Y A N t l y C = (A.allMeter y).read N l (s,errAll D Y A N t y C) := by
  have ha := C.regular Y N
  obtain ⟨s,hf,hg,_⟩ := signal_germ ha hy.profile.target t 0
  refine ⟨s,Prod.ext ((standard _).long_germ hf) ((standard _).short_germ hg),?_⟩
  apply (basis_static A.U (LinearIsometry.id : V →ₗᵢ[ℝ] V)).sensed ha hy.profile.target hf hg hl
  have he : Equation B N (C.wave Y N) (C.source Y N) := C.residual Y N
  change _ = -A.P.op s.f y - _ + -page A.p (C.source Y N) t y
  rw [(A.P.op_germ hf).eq_of_nhds,hf.eq_of_nhds,he.value ha hy.acts hq t]
  ring

theorem face_signal (hy : A.ready y) (hq : (cₐ).symm y ∈ B.D) (hz : A.R y = 0)
    (hl : l ≠ 0) (C : Column D M T) :
    ∃ s, (hy.atPoint.wallMeter hz).input s = wallRow D Y A C N t y ∧
      faceJet D Y A N t l y C = (hy.atPoint.wallMeter hz).read N l (s,errFace D Y A N t y C) := by
  have hp := hy.atPoint
  have ha := C.regular Y N
  have hb := C.part_reg Y A.factor N
  obtain ⟨s,hf,hg,heq⟩ := signal_germ hb hp.profile.target t
    (-δ (A.normal y) (A.P.op (page A.p (C.wave Y N) t)) y)
  refine ⟨s,Prod.ext (Prod.ext ((cross A.U).long_germ hf) heq) ((cross A.U).short_germ hg),?_⟩
  have hs : Static A.U.face (cross A.U) := basis_static A.U A.U.axis.axes
  apply hs.sensed hb hp.profile.target hf hg hl
  have he : Equation B N (C.wave Y N) (C.source Y N) := C.residual Y N
  change _ = -s.b - _ + _
  rw [heq,neg_neg,hf.eq_of_nhds]
  exact he.normal hB ha hb (C.aux.source_reg Y C.ρ C.c C.room.pos N _) (C.mul_part Y A.factor N)
    (hy.mono fun _ h ↦ h.acts) hq hp.profile hz _ (hp.wall hz).2 t

end Recovery.Compass

end RobustWave
