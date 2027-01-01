module

public import Solution.ChartBounds
public import Solution.TangentControl

/-! Polynomial cost of the calibrated rank bounds away from a shrinking boundary strip. -/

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
open Measurement Waves
variable {n j m : ℕ} {M : Mode (d+1) n} {D₀ : P₀.Collection p₀}
  {A : Compass B r} {v₀ : ℕ → ℝ}
local notation "cₐ" => chartAt (Vec (d+1)) A.p
local notation "cₗ" => chartAt (Vec (d+1)) L.guide.p
variable {D : ∀ i, P₀.Collection (p₁ i)} {v₁ : ι → ℕ → ℝ}
  {Y : ι → ℝ × X} {H : ι → Site n} {T : ι → Site (d+1)}
  {α : ι → ℕ}


theorem Course.interior (h : Course R₁ p₁)
    (hx : ∀ᶠ i in R₁.l, 1 ≤ (p₁ i).μ^j * u₁ i) :
    Poly R₁ (fun i ↦ loss (p₁ i) (u₁ i)) ∧
      ∀ᶠ i in R₁.l, sufficient (p₁ i) (u₁ i) := by
  have hp : ∀ᶠ i in R₁.l, 0 < u₁ i := hx.mono fun i hi ↦
    pos_of_mul_pos_right (zero_lt_one.trans_le hi) (pow_nonneg (p₁ i).pos.le _)
  have hi : Poly R₁ (fun i ↦ |u₁ i|⁻¹) := by
    apply (h.mu.pow j).mono
    filter_upwards [hp,hx] with i hi hh
    rw [Pi.pow_apply,abs_of_pos (pow_pos (p₁ i).pos _),abs_of_pos hi,
      abs_of_pos (inv_pos.mpr hi),inv_le_iff_one_le_mul₀ hi]
    exact hh
  have hl : Poly R₁ (fun i ↦ loss (p₁ i) (u₁ i)) := by
    apply ((h.mu.pow 2).mul ((Poly.const R₁ 1).add (hi.pow 15))).congr
    exact Eventually.of_forall fun i ↦ by simp [loss]
  have he := (((h.mu.pow 2).mul hl).pow 2).mul_rapid h.decay
  refine ⟨hl,?_⟩
  filter_upwards [he 0,hp] with i hh hr
  refine ⟨hr.ne',?_⟩
  rw [zpow_zero] at hh
  have hk := (le_abs_self _).trans hh
  simp only [Pi.mul_apply,Pi.pow_apply] at hk
  rw [←mul_assoc]
  have heq : exp (-(p₁ i).l/2)^2 = exp (-(p₁ i).l) := by
    rw [sq,←exp_add,add_halves]
  have hh' : ((p₁ i).μ^2 * loss (p₁ i) (u₁ i) * exp (-(p₁ i).l/2))^2 ≤ 1 := by
    rw [mul_pow,heq]; exact hk
  nlinarith

def fee (M : Mode (d+1) n) (p : Fuel) (x : ℝ) :=
  p.μ^5 * (if M.flag then p.μ^2 else loss p x)

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem matching (h : Course R₁ p₁) (D : ∀ i, P₀.Collection (p₁ i))
    (hL : L ∈ P₀.grid.blocks) (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i)) :
    Poly R₁ (fun i ↦ fee M (p₁ i) (r (Y i).2)) ∧
    ∀ᶠ i in R₁.l, Screen.Matches (axes L.guide M) P₀.C
      (synth fun k : (D i).keys ↦ atom L M ((D i).note k) (Y i))
      (fee M (p₁ i) (r (Y i).2)) P₀.s := by
  cases M
  · refine ⟨(h.mu.pow 5).mul (h.mu.pow 2),?_⟩
    exact ha.mono fun i hi ↦ (D i).face L hL _ hi.2.1 (hi.2.2.1 rfl)
  obtain ⟨hl,hs⟩ := h.interior (j:=j) (u₁:=fun i ↦ r (Y i).2)
    (ha.mono fun i hi ↦ hi.2.2.2 (by simp [Mode.flag]))
  refine ⟨(h.mu.pow 5).mul hl,?_⟩
  exact (ha.and hs).mono fun i hi ↦ (D i).full L hL _ hi.1.2.1 hi.2

end Recovery.Compass.Plan

end RobustWave
