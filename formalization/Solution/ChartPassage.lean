module

public import Solution.ChartAffine
public import Solution.BandPowers

/-! Passing from increasing polynomial tests to weighted chart estimates. -/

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


structure Course (R₁ : Scale ι) (p₁ : ι → Fuel) : Prop extends Rates R₁ p₁ where
  scale : ∀ i, R₁.ρ i = (p₁ i).μ
  slow : ∀ᶠ i in R₁.l, Slow (p₁ i)

theorem uniform {Y : Type*} (p : Y → Fuel) (hs : ∀ y, Slow (p y))
    {ok : ℕ → Y → Prop}
    (h : ∀ (R : Scale ℕ) (y : ℕ → Y), Course R (p ∘ y) →
      Tendsto id R.l atTop → ∀ᶠ i in R.l, ok i (y i)) :
    ∃ m, ∀ y : Y, (p y).Good m → ok m y := by
  suffices ∃ m, ∀ y, (p y).Good m → 1 ≤ (1:ℝ) → ok m y by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun y hg ↦ hm y hg le_rfl⟩
  apply power_test p (fun _ ↦ 1)
  intro R y hp ht hg _ he
  have he' (i) : R.ρ i = (p (y i)).μ := by simpa [Fuel.scale] using he i
  apply h R y _ ht
  refine ⟨⟨hp.thin,?_,?_,?_⟩,he',Eventually.of_forall fun i ↦ hs (y i)⟩
  · intro k
    exact (ht.eventually (eventually_ge_atTop k)).mono fun i hi ↦ (p (y i)).good_down (hg i) hi
  · apply (Poly.scale R).mono
    exact Eventually.of_forall fun i ↦ (p (y i)).carrier.trans
      ((he' i).symm.le.trans (le_abs_self _))
  simpa using hp.decay 1 zero_lt_one

theorem Course.mu (h : Course R₁ p₁) : Poly R₁ (fun i ↦ (p₁ i).μ) :=
  (Poly.scale R₁).congr (Eventually.of_forall h.scale)

theorem length_small (p : Fuel) : |length p| ≤ 1 := by
  rw [length,abs_of_pos (inv_pos.mpr (pow_pos p.pos _))]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ p.one)

theorem length_rate (R₁ : Scale ι) (p₁ : ι → Fuel) : Poly R₁ (length ∘ p₁) :=
  Poly.bdd (C:=1) (Eventually.of_forall fun i ↦ length_small (p₁ i))

omit [T2Space X] [IsManifold Iₘ ∞ X] [ChartedSpace V X] [MeasurableSpace X] in
theorem value_grade (hw : Z.get F =ᶠ[R₁.l] W.val) : Grade W 1 false (Z.get F) := by
  apply Grade.basic
  refine (Poly.const R₁ 1).congr ?_
  filter_upwards [hw,W.pos] with i hi hp
  simp [normalized,hi,hp.ne']

omit [T2Space X] in
theorem weight_jets (hu : Poly R₁ (fun i ↦ (p₁ i).μ))
    (hw : Grade W 1 c (Z.get (P₀.weight ∘ p₁))) : Jets Z 1 c (P₀.weight ∘ p₁) := by
  have hl : Poly R₁ (fun i ↦ (p₁ i).l) := by
    apply hu.mono
    exact Eventually.of_forall fun i ↦ by
      rw [abs_of_pos (p₁ i).lpos,abs_of_pos (p₁ i).pos]; exact (p₁ i).budget
  have hh : Reg (fixed P₀.φ) := P₀.reg.comp contMDiff_snd
  have hj := (Jets.parameter Z (Grade.plain hl W)).mul (Jets.fixed Z (Local.of_reg hh))
  exact hj.weight_exp hw

end Recovery.Compass.Plan

end RobustWave
