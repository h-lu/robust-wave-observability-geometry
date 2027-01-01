module

public import Solution.OrbitField
public import Solution.Lorentz

/-! Strong wave equation in the full domain and vanishing initial velocity. -/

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


include h in
theorem even (t : ℝ) : f (-t) = f t := by
  apply hilbert_inner_ext D.b
  intro i
  rw [h.coeff,h.coeff t,mul_neg,cos_neg]

theorem field_even (i : Fin n) (t : ℝ) (x : X) :
    h.field Y i (-t,x) = h.field Y i (t,x) := by
  simp only [field_eq,h.next.even]

theorem still (i : Fin n) (x : X) : dt (h.field Y i) (0,x) = 0 := by
  let g (t : ℝ) := h.field Y i (t,x)
  have hd : HasDerivAt g (deriv g 0) 0 :=
    ((time_reg (h.spacetime Y i) x).differentiable (by simp) 0).hasDerivAt
  have hh := hd.scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
  have he : (g ∘ (-fun t : ℝ ↦ t)) = g := funext fun t ↦ h.field_even Y i t x
  rw [he] at hh
  change deriv g 0 = 0
  have hc := hd.unique hh
  simp only [smul_eq_mul] at hc
  linarith

theorem acceleration (i : Fin n) (z : ℝ × X) :
    dt (dt (h.field Y i)) z = - h.next.field Y i z := by
  let p := d+1
  obtain ⟨A,_,he⟩ := Y.paint_op hB i (p := p) (k := 0) (by unfold p; omega)
  obtain ⟨g,hg,eq⟩ := h.iterate p
  have hv : (fun t ↦ h.field Y i (t,z.2)) = A z.2 ∘ g := funext fun t ↦ by
    rw [field_eq,eq,Function.comp_apply,he]
  have heq : (T).adjoint ∘ boost f = resolve hB n p ∘ g := funext eq
  have ha : (T).adjoint (boost (boost f) z.1) = resolve hB n p (boost g z.1) := by
    rw [map_boost _ h.next.smooth,heq,← map_boost _ hg.smooth]
  suffices boost (fun t ↦ h.field Y i (t,z.2)) z.1 = h.next.field Y i z by
    rw [← this,boost,neg_neg]
    rfl
  rw [hv,← map_boost _ hg.smooth,he,field_eq,ha]

theorem equation (i : Fin n) {z : ℝ × X} (hz : z.2 ∈ B.D) :
    Lorentz.box B (h.field Y i) z = h.field Y i z := by
  rw [Lorentz.box,h.acceleration,field,field,h.point Y hz]
  let A := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ)
  have hl : spaceLap B (h.field Y i) z = A (lap B (h.slice Y z.1).rep z.2) :=
    lap_map B A ((h.slice Y z.1).test.1 _)
  rw [hl]
  change A _ - -A (_ - _) = A _
  rw [map_sub]
  ring

end Modes.Swing

end RobustWave
