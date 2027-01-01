module

public import Solution.SentEquation

/-! Common operator representation for every derivative order and the exponentially small source. -/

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


def source (h : D.Swing f) (Y : Atlas B) (ρ : Window) (c : Bool) (S N : ℝ) (i : Fin n)
    (z : ℝ × X) :=
  boost (fun t ↦ h.wave Y ρ c S N i (t,z.2)) z.1 - h.next.wave Y ρ c S N i z -
    N^2 * h.wave Y ρ c S N i z

theorem actual (ht : 0 < S) (N : ℝ) (i : Fin n) {z : ℝ × X} (hz : z.2 ∈ B.D) :
    Lorentz.Repair.defect B (h.wave Y ρ c S N i) (fun _ ↦ N^2+1) z = h.source Y ρ c S N i z := by
  rw [Lorentz.Repair.defect,Pi.sub_apply,Pi.mul_apply,Lorentz.box,h.wave_lap Y ρ c ht N i hz,
    source,boost,dt]
  unfold dt
  simp only
  ring

theorem pair_op (ht : 0 < S) (i : Fin n) (k : ℕ) :
    ∃ (A : X → L₂ →L[ℝ] ℝ) (g : ℝ → L₂),
     ContMDiff Iₘ 𝓘(ℝ,L₂ →L[ℝ] ℝ) k A ∧ D.Swing g ∧
     (∀ c ρ N z, h.wave Y ρ c S N i z = A z.2 (send ρ c S N g z.1)) ∧
     (∀ c ρ N z, h.source Y ρ c S N i z = A z.2 (spill ρ c S N g z.1)) := by
  obtain ⟨A,g,ha,hg,he,hv⟩ := h.wave_op Y ht i k
  refine ⟨A,g,ha,hg,he,fun c ρ N z ↦ ?_⟩
  have he' : (fun t ↦ h.wave Y ρ c S N i (t,z.2)) = A z.2 ∘ send ρ c S N g :=
    funext fun t ↦ he c ρ N _
  rw [source,he',← map_boost _ (send_smooth ρ c ht N hg.smooth.continuous),
    he,hv,←spill_eq ρ c ht N hg.smooth,map_sub,map_sub,map_smul,smul_eq_mul]

theorem source_reg (ht : 0 < S) (N : ℝ) (i : Fin n) :
    ContMDiff Iₛ Iᵣ ∞ (h.source Y ρ c S N i) := by
  rw [contMDiff_infty]
  intro k
  obtain ⟨A,g,ha,hg,_,he⟩ := h.pair_op Y ht i k
  rw [funext (he c ρ N)]
  exact (ha.comp contMDiff_snd).clm_apply
    (((spill_smooth ρ c ht N hg.smooth).of_le
      (show (k:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).contMDiff.comp contMDiff_fst)

end Modes.Swing

end RobustWave
