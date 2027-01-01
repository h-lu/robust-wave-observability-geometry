module

public import Solution.OrbitAcceleration
public import Solution.EnergyRepresentative
public import Solution.FullSupport
public import Solution.WaveOperator
public import Solution.LinearImage

/-! Smooth Dirichlet representatives on spacetime and exact spatial equation. -/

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
theorem regular (t : ℝ) : Regular ((T).adjoint (boost f t)) := by
  intro p
  obtain ⟨g,_,he⟩ := h.iterate p
  exact ⟨_,he t⟩

def slice (t : ℝ) : Core hB n := Y.state (h.regular t)

theorem value (t : ℝ) : Core.valL hB n (h.slice Y t) = f t := by
  rw [← H₀.value_embed,slice,Y.realizes,h.recover]

theorem shifted (t : ℝ) : Core.shift hB n (h.slice Y t) = boost f t := by
  apply hilbert_inner_ext D.b
  intro i
  change ⟪D.b i,(h.slice Y t).shifted⟫ = _
  rw [D.core_form,h.value,h.boost_coeff]

theorem point {x : X} (hx : x ∈ B.D) (t : ℝ) :
    (h.next.slice Y t).rep x = (h.slice Y t).rep x - lap B (h.slice Y t).rep x := by
  apply hB.eqOn_of_ae (u := (h.next.slice Y t).rep) (v := (h.slice Y t).rep - lap B (h.slice Y t).rep)
    (h.next.slice Y t).test.1.continuous ((h.slice Y t).test.1.continuous.sub
      (hB.lap_smooth (h.slice Y t).test.1).continuous) _ hx
  have he := (h.slice Y t).shift_ae
  rw [h.shifted, ← h.next.value Y] at he
  exact (h.next.slice Y t).valL_ae.symm.trans he

def field (i : Fin n) (z : ℝ × X) : ℝ := (h.slice Y z.1).rep z.2 i

theorem field_eq (i : Fin n) (z : ℝ × X) :
    h.field Y i z = Y.paint i ((T).adjoint (boost f z.1)) z.2 :=
  Y.represents (h.regular z.1) _ _

theorem wall (i : Fin n) {x : X} (hx : x ∈ frontier B.D) (t : ℝ) :
    h.field Y i (t,x) = 0 := by
  rw [field,(h.slice Y t).test.2 _ hx]
  rfl

theorem spacetime (i : Fin n) : ContMDiff Iₛ Iᵣ ∞ (h.field Y i) := by
  rw [contMDiff_infty]
  intro k
  let p := d+k+1
  obtain ⟨A,ha,he⟩ := Y.paint_op hB i (p := p) (k := k) (by unfold p; omega)
  obtain ⟨g,hg,eq⟩ := h.iterate p
  have hv : h.field Y i = fun z ↦ A z.2 (g z.1) := funext fun z ↦ by
    rw [field_eq,eq,he]
  rw [hv]
  exact (ha.comp contMDiff_snd).clm_apply ((hg.smooth.of_le
    (show (k:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).contMDiff.comp contMDiff_fst)

end Modes.Swing

end RobustWave
