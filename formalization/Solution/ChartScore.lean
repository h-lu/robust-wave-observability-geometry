module

public import Solution.ChartRecovery
public import Solution.SurveyControl

/-! The polynomially positive generator sum and its stability under rapidly small shifts. -/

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


def score (D₀ : P₀.Collection p₀) (v : ℕ → ℝ) := size B (D₀.field v) (P₀.weight p₀)

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem score_nonneg (D₀ : P₀.Collection p₀) (v : ℕ → ℝ) (z : ℝ × X) :
    0 ≤ score D₀ v z := by
  simp only [score,size,Pi.add_apply,Pi.pow_apply]; positivity

theorem score_unit (h : Course R₁ p₁) (hs : s < P₀.b)
    (hL : L ∈ P₀.grid.blocks) (hw : ∀ᶠ i in R₁.l, Won M (D i) s j m (v₁ i))
    (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i)) :
    ∃ W : Weight R₁, UnitAt W 0 (fun i ↦ score (D i) (v₁ i) (Y i)) := by
  obtain ⟨q,hq⟩ := plot h hs ha
  let W : Weight R₁ := ⟨fun i ↦ P₀.weight (p₁ i) (Y i),Eventually.of_forall fun _ ↦ P₀.weight_pos ..⟩
  let Z : Track (d+1) X W := ⟨Y,q,hq.along⟩
  have he : Z.get (P₀.weight ∘ p₁) =ᶠ[R₁.l] W.val := EventuallyEq.rfl
  have hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2 := by
    filter_upwards [hq.mem,R₁.pos] with i hi hp
    exact (neg_nonpos.mpr (inv_pos.mpr hp).le).trans (P₀.factor.nonnegative hi.2)
  have hf := h.toRates.approx D (Z:=Z) (v₁:=v₁) hq.time hq.body hb h.mu h.slow (value_grade he)
    (hw.mono fun i hi ↦ hi.mem)
  exact ⟨W,recover (M:=M) (Z:=Z) (L:=L) (p₁:=p₁) (H₁:=P₀.weight ∘ p₁)
    (F:=fun i ↦ (D i).field (v₁ i)) P₀.body h.thin hq.chart (hq.mem.mono fun _ hi ↦ hi.1) he
    (ha.mono fun i hi ↦ hi.2.2.1) hf (reading_unit W h hL hw ha)⟩

namespace Plot
variable (h : Plot P₀ L R₁ p₁ Y q₀) (D : ∀ i, P₀.Collection (p₁ i))
    (hv : ∀ᶠ i in R₁.l, v₁ i ∈ cube ℕ)
include h hv

theorem differential (hc : CloseBy R₁ T (coordinates L ∘ Y)) :
    let H := fun i ↦ localField L.guide.p (score (D i) (v₁ i))
    (∀ᶠ i in R₁.l, DifferentiableAt ℝ (H i) (T i)) ∧
      Poly R₁ (fun i ↦ ‖fderiv ℝ (H i) (T i)‖) := by
  obtain ⟨W,Z,hZ,hq,hw,he⟩ := h.shift hc
  have hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2 := by rw [hZ]; exact h.border hc
  have hw' := value_grade (EventuallyEq.of_eq hw)
  have hf := h.course.toRates.approx D (Z:=Z) (hq.symm ▸ h.time) (hq.symm ▸ h.body) hb
    h.course.mu h.course.slow hw' hv
  have hp : Z.limit.2 ∈ (cₗ).source := hq.symm ▸ (L.valid h.chart).1
  have hh := (hf.field.size (weight_jets h.course.mu hw') (Z.weigh (EventuallyEq.of_eq hw))
    P₀.body).chart hp
  constructor
  · filter_upwards [he,hh.reg] with i hi hi'
    rw [←hi]
    exact (flat_local hi').differentiableAt (by simp)
  have hd := (der_bound hh).poly
  rw [normalized_zero] at hd
  exact hd.congr (he.mono fun i hi ↦ congrArg
    (fun z ↦ ‖fderiv ℝ (localField L.guide.p (score (D i) (v₁ i))) z‖) hi)

theorem compare (hc : CloseBy R₁ T (coordinates L ∘ Y)) :
    Rapid R₁ ((fun i ↦ score (D i) (v₁ i) (Y i)) -
      (fun i ↦ score (D i) (v₁ i) (decode L.guide.p (T i)))) := by
  have hh := hc.family (H₁:=fun i ↦ localField L.guide.p (score (D i) (v₁ i)))
    h.course.thin (fun _ hz ↦ h.differential D hv hz)
  apply Rapid.mono hh.symm
  filter_upwards [h.mem] with i hi
  simp only [Pi.sub_apply,Function.comp_apply,coordinates,Real.dist_eq,abs_abs,
    show localField L.guide.p (score (D i) (v₁ i)) (coord (d:=d+1) L.guide.p (Y i)) =
      score (D i) (v₁ i) (Y i) from congrArg _ (decode_coord (L.valid hi.1).1)]
  exact le_rfl

end Plot

end Recovery.Compass.Plan

end RobustWave
