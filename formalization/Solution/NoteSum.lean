module

public import Solution.NoteDecay
public import Solution.VaryingFields
public import Solution.UniformCoefficients

/-! Linear combinations of the columns preserve their weighted estimates and rapid residuals. -/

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


variable {D : ∀ i, P₀.Collection (p₁ i)} {v₁ : ι → ℕ → ℝ}

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem weight_pos (P₀ : Plan B r) (p : Fuel) (z : ℝ × X) : 0 < P₀.weight p z :=
  exp_pos _

namespace Collection
variable (D₀ : P₀.Collection p₀)
def term (u : ℕ → ℝ) (k : ℕ) : ℝ × X → ℝ :=
  (u k * exp (p₀.l*(D₀.note k).a)) • (D₀.note k).f

def field (u : ℕ → ℝ) := ∑ k ∈ D₀.keys, D₀.term u k

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem reg (u : ℕ → ℝ) : Reg (D₀.field u) := by
  unfold field
  rw [show (∑ k ∈ D₀.keys, D₀.term u k) = fun z ↦ ∑ k ∈ D₀.keys, D₀.term u k z
    by funext z; rw [Finset.sum_apply]]
  exact ContMDiff.sum (f:=D₀.term u) fun k _ ↦ contMDiff_const.mul (D₀.note k).reg

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem off (u : ℕ → ℝ) (h : q₀.2 ∉ P₀.O) : D₀.field u =ᶠ[𝓝 q₀] 0 := by
  have hn (k : ℕ) : (D₀.note k).f =ᶠ[𝓝 q₀] 0 :=
    by_contra fun h' ↦ h ((D₀.note k).support q₀ h').1
  filter_upwards [D₀.keys.finite_toSet.eventually_all.mpr fun k _ ↦ hn k] with z hz
  simp only [field,Finset.sum_apply,Pi.zero_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by simp [term,hz k hk]

end Collection

variable (h : Rates R₁ p₁)
include h

theorem Rates.approx (D : ∀ i, P₀.Collection (p₁ i))
    (ht : |Z.limit.1| < P₀.b) (hq : Z.limit.2 ∈ B.D)
    (hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2)
    (hu : Poly R₁ (fun i ↦ (p₁ i).μ)) (hs : ∀ᶠ i in R₁.l, Slow (p₁ i))
    (hw : Grade W 1 false (Z.get (P₀.weight ∘ p₁)))
    (hv : ∀ᶠ i in R₁.l, v₁ i ∈ cube ℕ) :
    ApproxField B (fixed r) Z false (massField ∘ p₁) (fun i ↦ (D i).field (v₁ i)) := by
  have hc : Poly R₁ (fun i ↦ ((D i).keys.card : ℝ)) := by
    apply hu.mono
    exact Eventually.of_forall fun i ↦ by simpa [abs_of_pos (p₁ i).pos] using (D i).count
  apply ApproxField.sum_all (Y:=fun i ↦ (D i).term (v₁ i)) h.thin
    (Local.of_reg P₀.factor.fixed_reg) hc
  intro j
  let Y i := (D i).note (j i)
  let a i := v₁ i (j i) * exp ((p₁ i).l * (Y i).a)
  rcases h.thin.split (fun i ↦ (Y i).f =ᶠ[𝓝 (Z.atPt i)] 0) with ho|ho
  · apply ApproxField.off
    filter_upwards [ho] with i hi
    filter_upwards [hi] with z hz
    change a i * (Y i).f z = 0
    simp [hz]
  have ha : Grade W 1 false a := by
    apply grade_factor hw hu
    filter_upwards [ho,hv] with i hi hi'
    have h' := ((Y i).support _ hi).2
    rw [ratio,← div_eq_mul_inv, div_le_iff₀ (P₀.weight_pos ..)] at h'
    have hh := exp_pos ((p₁ i).l * (Y i).a)
    rw [abs_of_nonneg (mul_nonneg (hi'.1 (j i)) hh.le)]
    exact (mul_le_of_le_one_left hh.le (hi'.2 _)).trans h'
  have hp := Jets.parameter Z ha
  have hf := h.part Y ht hq
  have he := h.residual Y ht hq hb hu hs
  refine ⟨by simpa only [add_zero] using! hp.mul hf,?_⟩
  have hd := hp.mul he
  rw [add_zero] at hd
  apply hd.congr
  filter_upwards with i
  filter_upwards with z
  change _ = defect B (fixed r * (a i • (Y i).f)) (massField (p₁ i)) z
  rw [mul_smul_comm]
  exact (Local.scale_defect (Local.of_reg (P₀.factor.fixed_reg.mul (Y i).reg))
    B (massField (p₁ i)) (a i)).symm

end Recovery.Compass.Plan

end RobustWave
