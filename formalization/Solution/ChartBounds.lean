module

public import Solution.ChartPaths
public import Solution.ReadingSite

/-! Polynomial derivative bounds for all coefficients on a shrinking neighborhood of the plotted set. -/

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


namespace Plot
variable (h : Plot P₀ L R₁ p₁ Y q₀)
include h

omit [T2Space X] in
theorem sample (M : Mode (d+1) n) (he : Z.limit = q₀)
    (hw : Z.get (P₀.weight ∘ p₁) =ᶠ[R₁.l] W.val)
    (hf : Jets Z 1 false F) :
    Sampled (Z.chart (p:=L.guide.p) (he.symm ▸ (L.valid h.chart).1)) 0
      (fun i ↦ read L M (p₁ i) (P₀.weight (p₁ i)) (F i)) := by
  have hp : Z.limit.2 ∈ (cₗ).source := he.symm ▸ (L.valid h.chart).1
  have hg := (M.field_jets P₀.factor hf).chart hp
  have hh := ((weight_jets h.course.mu (value_grade hw)).inv (Z.weigh hw)).chart hp
  exact (frame L.guide M).grades hg (Jets.parameter _ (Grade.plain (length_rate R₁ p₁) W)) hh

theorem rates (D : ∀ i, P₀.Collection (p₁ i))
    (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i))
    (hv : ∀ᶠ i in R₁.l, v₁ i ∈ cube ℕ) (hc : CloseBy R₁ H (place L M ∘ Y)) :
    let Y₀ := fun i ↦ data L M (D i) (v₁ i)
    Poly R₁ (fun i ↦ ‖Y₀ i (H i)‖) ∧ (∀ᶠ i in R₁.l, DifferentiableAt ℝ (Y₀ i) (H i)) ∧
      Poly R₁ (fun i ↦ ‖fderiv ℝ (Y₀ i) (H i)‖) := by
  obtain ⟨hh,hc'⟩ := h.lifted ha hc
  obtain ⟨W,Z,hZ,hq,hw,he⟩ := h.shift hc'
  have hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2 := by rw [hZ]; exact h.border hc'
  have hf := h.course.toRates.approx D (Z:=Z) (hq.symm ▸ h.time) (hq.symm ▸ h.body) hb
    h.course.mu h.course.slow (value_grade (EventuallyEq.of_eq hw)) hv
  have hs := h.sample M hq (EventuallyEq.of_eq hw) hf.field
  let Z₀ := fun i ↦ read L M (p₁ i) (P₀.weight (p₁ i)) ((D i).field (v₁ i))
  have hg : Poly R₁ (fun i ↦ ‖Z₀ i (coordinates L (Z.atPt i))‖) := by
    simpa only [normalized_zero] using! hs.value.poly
  have hd : Poly R₁ (fun i ↦ ‖fderiv ℝ (Z₀ i) (coordinates L (Z.atPt i))‖) := by
    simpa only [normalized_zero] using! hs.derivative.poly
  have hu := (up_reg L.guide M).differentiable (by simp)
  have hk := Poly.lim ((up_reg L.guide M).continuous_fderiv (by simp) |>.norm
    |>.continuousAt |>.tendsto |>.comp hh)
  have hr : ∀ᶠ i in R₁.l, DifferentiableAt ℝ (Z₀ i) (up L.guide M (H i)) := by
    filter_upwards [he,hs.reg] with i hi hj
    rw [←show coordinates L (Z.atPt i) = up L.guide M (H i) from hi]
    exact hj.differentiableAt (by simp)
  refine ⟨hg.congr ?_,hr.mono (fun i hi ↦ hi.comp (H i) (hu _)),(hd.mul hk).mono ?_⟩
  · exact he.mono fun i hi ↦ congrArg (fun x ↦ ‖Z₀ i x‖) hi
  filter_upwards [hr,he] with i hi he'
  change |‖fderiv ℝ (Z₀ i ∘ up L.guide M) (H i)‖| ≤
    |‖fderiv ℝ (Z₀ i) (coordinates L (Z.atPt i))‖ * ‖fderiv ℝ (up L.guide M) (H i)‖|
  rw [show coordinates L (Z.atPt i) = up L.guide M (H i) from he']
  exact Depot.norm_comp hi (hu _)

theorem bounds (D : ∀ i, P₀.Collection (p₁ i))
    (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i)) (ht : Tendsto α R₁.l atTop) :
    ∀ᶠ i in R₁.l, ∀ v ∈ cube ℕ, Budget.Test (R₁.ρ i ^ α i)
      (data L M (D i) v) (place L M (Y i)) := by
  apply when_all h.course.thin
  intro v hv
  have hh := (h.rates D ha hv (CloseBy.refl R₁ (place L M ∘ Y))).1
  have hv₀ := below_rising hh ht
  simp only [Budget.Test]
  apply Eventually.and (hv₀.mono fun _ hi ↦ (le_abs_self _).trans hi)
  apply when_all h.course.thin
  intro u hd
  have hc : CloseBy R₁ u (place L M ∘ Y) := by
    apply rapid_rising ht
    filter_upwards [hd,R₁.pos] with i hi hp
    have hs := pow_pos hp (α i)
    rw [abs_of_nonneg dist_nonneg]
    rw [one_div] at hi
    exact hi.trans (inv_anti₀ hs (Budget.ge hs.le))
  obtain ⟨_,h₁,h₂⟩ := h.rates D ha hv hc
  exact h₁.and ((below_rising h₂ ht).mono fun _ hi ↦ (le_abs_self _).trans hi)

end Plot

end Recovery.Compass.Plan

end RobustWave
