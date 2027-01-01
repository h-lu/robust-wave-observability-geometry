module

public import Solution.PhysicalRows

/-! Transfer of the local array readings to the actual scalar columns, using the physical quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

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


namespace Column
variable (C : Column D M T) (Y : Atlas B) (hr : Factor B r) (N t : ℝ)

theorem admits (hr : Factor B r) (N : ℝ) :
    ∃ b, Reg b ∧ fixed r * b = C.wave Y N :=
  divide_global hB hr (C.regular Y N) (fun t _ hq ↦ C.boundary Y N t hq)

def part (hr : Factor B r) (N : ℝ) := (C.admits Y hr N).choose
theorem part_reg : Reg (C.part Y hr N) := (C.admits Y hr N).choose_spec.1
theorem mul_part : fixed r * C.part Y hr N = C.wave Y N := (C.admits Y hr N).choose_spec.2

theorem observed (I : Instrument hB Y p x) (hy : I.O ∈ 𝓝 y) :
    I.F (C.data N t).1 =ᶠ[𝓝 y] page p (C.wave Y N) t ∧
    I.F (C.data N t).2 =ᶠ[𝓝 y] page p (dt (C.wave Y N)) t := by
  have he (w) : I.F w =ᶠ[𝓝 y] view p (state hB Y w) := by
    filter_upwards [hy] with z hz
    exact I.read w hz
  constructor
  · have h := he (C.data N t).1
    rw [C.pos_read Y] at h
    exact h
  have h := he (C.data N t).2
  rw [C.vel_read Y] at h
  exact h

theorem raw_eq (I : Instrument hB Y p x) (hy : I.O ∈ 𝓝 y) :
    ordinary p (C.wave Y N) t y = flatReader I.F (C.data N t,y) := by
  obtain ⟨h₁,h₂⟩ := C.observed Y N t I hy
  exact Prod.ext ((standard _).long_germ h₁.symm) ((standard _).short_germ h₂.symm)
end Column

variable {J : Straight R x} {L : Directions (d+1) d}

theorem ambient_face (W : Face B p r P L J) (I : Instrument hB Y p x) :
    ∀ᶠ y in 𝓝 x, R y = 0 → ∀ n, δ n R y = -1 →
    ∀ C : Column D M T, ∀ N t,
      wallRead p L P n (C.wave Y N) (C.part Y W.factor N) t y =
        faceReader P J L I.F (C.data N t,y) := by
  filter_upwards [W.usable I.near,W.profile.near,eventually_eventually_nhds.mpr I.near]
    with y hy he ho hz n hn C N t
  obtain ⟨hu,hv⟩ := C.valid Y N t I
  obtain ⟨hu',hv'⟩ := C.observed Y N t I ho
  obtain ⟨_,_,hh,hh',hk⟩ := hy _ _ hu hv
  exact wall_eq hB W.factor he hz (C.part_reg Y W.factor N) (C.mul_part Y W.factor N)
    n hn t hu.1 hv.1 hu' hv' hh hh' hk

end Recovery

end RobustWave
