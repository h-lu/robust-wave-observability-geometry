module

public import Solution.CompatibleOdd
public import Solution.SentData

/-! The transmuted cosine orbit lies in every resolvent range and gives a smooth Dirichlet field. -/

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


def warmed (_h : D.Swing f) (ρ : Window) (c : Bool) (S N t : ℝ) : H₀ hB n :=
  (T).adjoint (send ρ c S N (boost f) t)

theorem warm_value (ht : 0 < S) (N t : ℝ) :
    T (h.warmed ρ c S N t) = send ρ c S N f t := by
  have he : ⇑((T).comp (T).adjoint) ∘ boost f = f := funext h.recover
  change ((T).comp (T).adjoint) (send ρ c S N (boost f) t) = _
  rw [map_send _ ρ c ht N h.next.smooth.continuous,he]

theorem warm_eq {p : ℕ} {g : ℝ → L₂} (hg : D.Swing g)
    (he : ∀ t, (T).adjoint (boost f t) = resolve hB n p (g t))
    (ht : 0 < S) (N t : ℝ) :
    h.warmed ρ c S N t = resolve hB n p (send ρ c S N g t) := by
  have he' : (T).adjoint ∘ boost f = resolve hB n p ∘ g := funext he
  rw [warmed,map_send _ ρ c ht N h.next.smooth.continuous,he',
    ← map_send _ ρ c ht N hg.smooth.continuous]

theorem warm_regular (ht : 0 < S) (N t : ℝ) : Regular (h.warmed ρ c S N t) := by
  intro p
  obtain ⟨g,hg,he⟩ := h.iterate p
  exact ⟨_,h.warm_eq ρ c hg he ht N t⟩

def wave (h : D.Swing f) (Y : Atlas B) (ρ : Window) (c : Bool) (S N : ℝ) (i : Fin n)
    (z : ℝ × X) := Y.paint i (h.warmed ρ c S N z.1) z.2

theorem wave_op (ht : 0 < S) (i : Fin n) (k : ℕ) :
    ∃ (A : X → L₂ →L[ℝ] ℝ) (g : ℝ → L₂),
     ContMDiff Iₘ 𝓘(ℝ,L₂ →L[ℝ] ℝ) k A ∧ D.Swing g ∧
     (∀ c ρ N z, h.wave Y ρ c S N i z = A z.2 (send ρ c S N g z.1)) ∧
     (∀ c ρ N z, h.next.wave Y ρ c S N i z = A z.2 (send ρ c S N (boost g) z.1)) := by
  let p := d+k+1
  obtain ⟨A,ha,he⟩ := Y.paint_op hB i (p := p) (k := k) (by unfold p; omega)
  obtain ⟨g,hg,eq⟩ := h.iterate p
  have heq : (T).adjoint ∘ boost f = resolve hB n p ∘ g := funext eq
  have ha' (t : ℝ) : (T).adjoint (boost (boost f) t) = resolve hB n p (boost g t) := by
    rw [map_boost _ h.next.smooth,heq,← map_boost _ hg.smooth]
  refine ⟨A,g,ha,hg,fun c ρ N z ↦ ?_,fun c ρ N z ↦ ?_⟩
  · rw [wave,h.warm_eq ρ c hg eq ht,he]
  rw [wave,h.next.warm_eq ρ c hg.next ha' ht,he]

theorem wave_reg (ht : 0 < S) (N : ℝ) (i : Fin n) :
    ContMDiff Iₛ Iᵣ ∞ (h.wave Y ρ c S N i) := by
  rw [contMDiff_infty]
  intro k
  obtain ⟨A,g,ha,hg,he,_⟩ := h.wave_op Y ht i k
  rw [funext (he c ρ N)]
  exact (ha.comp contMDiff_snd).clm_apply
    (((send_smooth ρ c ht N hg.smooth.continuous).of_le
      (show (k:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).contMDiff.comp contMDiff_fst)

theorem wave_wall (ht : 0 < S) (N : ℝ) (i : Fin n) {x : X} (hx : x ∈ frontier B.D)
    (t : ℝ) : h.wave Y ρ c S N i (t,x) = 0 :=
  Y.wall i (h.warm_regular ρ c ht N t) hx

end Modes.Swing

end RobustWave
