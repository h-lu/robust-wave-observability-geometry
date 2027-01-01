module

public import Solution.LocalInstrument
public import Solution.TimeBox

/-! Compatibility of all transmuted position and velocity profiles through the second shifted power. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes.Swing

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
variable {D} {f : ℝ → Lp (Vec n) 2 B.vol} (h : D.Swing f) (Y : Atlas B)
open Transmute
variable {S M N : ℝ} (ρ : Window) (c : Bool)


open Compatible Lorentz

omit [BorelSpace X] [SecondCountableTopology X] in
theorem two_steps {a b g : X → ℝ} (ha : ContMDiff Iₘ Iᵣ ∞ a)
    (hb : ContMDiff Iₘ Iᵣ ∞ b) (he : EqOn (op B a) b B.D)
    (hi : EqOn (op B b) g B.D) (h₁ : ∀ x ∈ frontier B.D, a x = 0)
    (h₂ : ∀ x ∈ frontier B.D, b x = 0) (h₃ : ∀ x ∈ frontier B.D, g x = 0)
    (hB : Admissible B) : Fits B 2 a := by
  have hop : EqOn (op B (op B a)) (op B b) (interior B.D) := by
    intro x hx
    have hh : op B a =ᶠ[𝓝 x] b := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      exact he (interior_subset hy)
    exact congrArg₂ (· - ·) hh.eq_of_nhds (lap_germ B hh)
  have hc := hop.closure (Compatible.smooth hB (Compatible.smooth hB ha)).continuous (Compatible.smooth hB hb).continuous
  rw [hB.2.2.2.1] at hc
  intro j hj x hx
  have hx' := hB.2.1.isClosed.closure_subset hx.1
  interval_cases j
  · exact h₁ _ hx
  · exact (he hx').trans (h₂ _ hx)
  exact (hc hx').trans ((hi hx').trans (h₃ _ hx))

theorem slice_op (ht : 0 < S) (N : ℝ) (i : Fin n) (t : ℝ) :
    EqOn (op B (fun x ↦ h.wave Y ρ c S N i (t,x)))
      (fun x ↦ h.next.wave Y ρ c S N i (t,x)) B.D := by
  intro x hx
  change h.wave Y ρ c S N i (t,x) - spaceLap B (h.wave Y ρ c S N i) (t,x) = _
  rw [h.wave_lap Y ρ c ht N i hx,sub_sub_cancel]

theorem fits (ht : 0 < S) (N : ℝ) (i : Fin n) (t : ℝ) :
    Fits B 2 (fun x ↦ h.wave Y ρ c S N i (t,x)) :=
  two_steps (space_reg (h.wave_reg Y ρ c ht N i) _)
    (space_reg (h.next.wave_reg Y ρ c ht N i) _) (h.slice_op Y ρ c ht N i t)
    (h.next.slice_op Y ρ c ht N i t) (fun _ hx ↦ h.wave_wall Y ρ c ht N i hx t)
    (fun _ hx ↦ h.next.wave_wall Y ρ c ht N i hx t)
    (fun _ hx ↦ h.next.next.wave_wall Y ρ c ht N i hx t) hB

theorem velocity_op (ht : 0 < S) (N : ℝ) (i : Fin n) (t : ℝ) :
    EqOn (op B (fun x ↦ dt (h.wave Y ρ c S N i) (t,x)))
      (fun x ↦ dt (h.next.wave Y ρ c S N i) (t,x)) B.D := by
  intro x hx
  let u := h.wave Y ρ c S N i
  let v := h.next.wave Y ρ c S N i
  have he : (fun s ↦ (u - spaceLap B u) (s,x)) = (fun s ↦ v (s,x)) :=
    funext fun s ↦ h.slice_op Y ρ c ht N i s hx
  have hh : dt (u - spaceLap B u) (t,x) = dt v (t,x) := congrArg (deriv · t) he
  have hu := h.wave_reg Y ρ c ht N i
  rw [dt_diff hu (hB.spaceLap_reg hu),dt_spaceLap B hu] at hh
  exact hh

theorem velocity_wall (ht : 0 < S) (N : ℝ) (i : Fin n) (t : ℝ) {x : X} (hx : x ∈ frontier B.D) :
    dt (h.wave Y ρ c S N i) (t,x) = 0 := by
  rw [dt,funext (h.wave_wall Y ρ c ht N i hx),deriv_const]

theorem velocity_fits (ht : 0 < S) (N : ℝ) (i : Fin n) (t : ℝ) :
    Fits B 2 (fun x ↦ dt (h.wave Y ρ c S N i) (t,x)) :=
  two_steps (space_reg (dt_reg (h.wave_reg Y ρ c ht N i)) _)
    (space_reg (dt_reg (h.next.wave_reg Y ρ c ht N i)) _) (h.velocity_op Y ρ c ht N i t)
    (h.next.velocity_op Y ρ c ht N i t) (fun _ hx ↦ h.velocity_wall Y ρ c ht N i t hx)
    (fun _ hx ↦ h.next.velocity_wall Y ρ c ht N i t hx)
    (fun _ hx ↦ h.next.next.velocity_wall Y ρ c ht N i t hx) hB

end Modes.Swing

end RobustWave
