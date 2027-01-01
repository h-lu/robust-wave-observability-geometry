module

public import Solution.ChartReading
public import Solution.ModeLinear

/-! On any chart the physical readings are exactly the sum of the measured columns. -/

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
open Measurement Waves
variable {n j m : ℕ} {M : Mode (d+1) n} {D₀ : P₀.Collection p₀}
  {A : Compass B r} {v₀ : ℕ → ℝ}
local notation "cₐ" => chartAt (Vec (d+1)) A.p
local notation "cₗ" => chartAt (Vec (d+1)) L.guide.p


omit [IsManifold Iₘ ∞ X] in
theorem sum_at (D₀ : P₀.Collection p₀) (M : Mode (d+1) n) (v : ℕ → ℝ) (z : ℝ × X) :
    M.field r (D₀.field v) z = ∑ k ∈ D₀.keys, (v k * exp (p₀.l*(D₀.note k).a)) *
      M.field r (D₀.note k).f z := by
  unfold Mode.field
  split
  · simp [Collection.field,Collection.term,Finset.sum_apply]
  simp only [Pi.mul_apply,Collection.field,Finset.sum_apply,Collection.term,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm .. 

theorem Eligible.linear (h : Eligible L M P₀ s j p₀ q₀) (D₀ : P₀.Collection p₀) (v : ℕ → ℝ) :
    data L M D₀ v (place L M q₀) = ∑ k ∈ D₀.keys, v k • atom L M (D₀.note k) q₀ := by
  let z := coord (d:=d+1) L.guide.p q₀
  let A := frame L.guide M
  let f k := localField (d:=d+1) L.guide.p (M.field r (D₀.note k).f)
  let t k := exp (p₀.l*(D₀.note k).a)
  have hf (k) : ∃ g, Sm g ∧ g =ᶠ[𝓝 z] f k := by
    apply extend_germ
    have hx : z.2 ∈ (cₗ).target := (cₗ).map_source (L.valid h.2.1.2.1).1
    filter_upwards [target_near (z:=z) hx] with y hy
    exact local_regular hy (M.field_regular P₀.factor (Local.of_reg (D₀.note k).reg)).self_of_nhds
  choose g hg he using hf
  have hh : localField L.guide.p (M.field r (D₀.field v)) =ᶠ[𝓝 z]
      ∑ k ∈ D₀.keys, (v k * t k) • g k := by
    filter_upwards [D₀.keys.finite_toSet.eventually_all.mpr fun k _ ↦ he k] with y hy
    rw [Finset.sum_apply]
    change M.field r (D₀.field v) (decode L.guide.p y) = _
    rw [sum_at]
    exact Finset.sum_congr rfl fun k hk ↦ congrArg ((v k * t k) * ·) (hy k hk).symm
  rw [h.data_eq,measure,A.congr hh,A.sum (F:=fun k ↦ (v k * t k) • g k) (fun k _ ↦ contDiff_const.mul (hg k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [A.scale (hg k),A.congr (he k),A.param]
  unfold atom measure
  rw [Frame.param,ratio,mul_assoc]

theorem Eligible.affine (h : Eligible L M P₀ s j p₀ q₀) (D₀ : P₀.Collection p₀) (v : ℕ → ℝ) :
    data L M D₀ v (place L M q₀) = data L M D₀ 0 (place L M q₀) +
      ∑ k ∈ D₀.keys, v k • atom L M (D₀.note k) q₀ := by
  rw [h.linear,h.linear]
  simp only [Pi.zero_apply,jzero_smul,Finset.sum_const_zero,zero_add]

end Recovery.Compass.Plan

end RobustWave
