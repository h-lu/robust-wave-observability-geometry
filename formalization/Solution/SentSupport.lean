module

public import Solution.SentResidual

/-! Persistence of spatial support under the compact transmutation in auxiliary time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes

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
namespace Swing
variable {D} {f : ℝ → Lp (Vec n) 2 B.vol} (h : D.Swing f) (Y : Atlas B)
open Transmute
variable {S M N : ℝ} (ρ : Window) (c : Bool)


theorem from_resolvent (p : ℕ) (ht : 0 < S) (N t : ℝ) :
    (h.resolved p).warmed ρ c S N t = resolve hB n p (send ρ c S N f t) := by
  apply H₀.value_injective hB n
  rw [warm_value _ _ _ ht,map_send _ _ _ ht N h.smooth.continuous,
    map_send _ _ _ ht N ((resolve hB n p).continuous.comp h.smooth.continuous)]

theorem read_resolvent (p : ℕ) (ht : 0 < S) (N : ℝ) (i : Fin n) (z : ℝ × X) :
    (h.resolved p).wave Y ρ c S N i z =
      Y.paint i (resolve hB n p (send ρ c S N f z.1)) z.2 := by
  rw [wave,h.from_resolvent ρ c p ht]

theorem wave_at (ht : 0 < S) (N : ℝ) (i : Fin n) (t : ℝ) (x : X) :
    h.wave Y ρ c S N i (t,x) =
      send ρ c S N (fun s ↦ h.field Y i (s,x)) t := by
  let p := d+1
  obtain ⟨A,_,ha⟩ := Y.paint_op hB i (p:=p) (k:=0) (by unfold p;omega)
  obtain ⟨g,hg,he⟩ := h.iterate p
  have he' : (fun s ↦ h.field Y i (s,x)) = A x ∘ g := funext fun s ↦ by
    rw [field_eq,Function.comp_apply,he,ha]
  rw [he',←map_send _ ρ c ht N hg.smooth.continuous,ha,wave,h.warm_eq ρ c hg he ht]

theorem wave_zero (ht : 0 < S) (N : ℝ) (i : Fin n) (t : ℝ) (x : X)
    (he : ∀ s : ℝ, |s| ≤ ρ.rOut → h.field Y i (s,x) = 0) :
    h.wave Y ρ c S N i (t,x) = 0 := by
  rw [h.wave_at Y ρ c ht,send,pour]
  have hu : crop ρ (fun s ↦ h.field Y i (s,x)) = 0 := by
    funext s
    by_cases hs : ρ s = 0
    · simp [crop,hs]
    simp [crop,he s (Transmute.support le_rfl hs)]
  simp [hu]

end Swing

open Dirichlet Transmute
variable (Y : Atlas B) {p : ℕ} {χ : X → ℝ} {L S : ℝ} {F : Lp (Vec n) 2 B.vol}
  {u : Core hB n} {x : X} {ρ σ : Window}

theorem sent_speed (i : Fin n) (hp : d+2 ≤ 2*p+2)
    (hf : resolve hB n p F = Core.embed hB n u)
    (hχ : ContMDiff 𝓘(ℝ,Vec (d+1)) 𝓘(ℝ,ℝ) ∞ χ)
    (hu : ∀ x ∈ B.D, 0 < χ x → u.rep =ᶠ[𝓝 x] 0)
    (hL : 0 < L) (hc : ∀ x ∈ B.D, gradDot B χ χ x ≤ L^2)
    (hx : x ∈ B.D) (hh : L * (ρ.rOut + σ.rOut) ≤ χ x)
    (ht : 0 < S) (N : ℝ) (c : Bool) (t : ℝ) :
    (D.softened σ F p).wave Y ρ c S N i (t,x) = 0 :=
  (D.softened σ F p).wave_zero Y ρ c ht N i t x fun _ hs ↦
    D.window_speed Y i hp hf hχ hu hL hc σ hx
      (le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hs _) hL.le) hh)
end Modes

end RobustWave
