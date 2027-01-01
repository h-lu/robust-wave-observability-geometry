module

public import Solution.CentralPlan
public import Solution.ResidualLaws

/-! Embedding a finite solution into a larger family with individually rescaled columns. -/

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


def silent [T2Space X] (P₀ : Plan B r) (p₀ : Fuel) : P₀.Note p₀ where
  a := 0
  f := 0
  e := 0
  reg := contMDiff_const
  smooth := contMDiff_const
  wall := by intro z _;rw [mul_zero,defect_zero]
  support z h := (h (EventuallyEq.rfl)).elim
  wave k _ L _ z _ := by
    have hn := p₀.lpos.trans_le p₀.amplifies
    rw [mul_zero,localNorm,show localField L.guide.p (0:ℝ × X → ℝ) = (0:Site (d+1) → ℝ)
      from rfl,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
  tail k _ L _ z _ := by
    have hn := p₀.lpos.trans_le p₀.amplifies
    rw [localNorm,show localField L.guide.p (0:ℝ × X → ℝ) = (0:Site (d+1) → ℝ)
      from rfl,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} {K D : ℝ}
  {E : Vec m →ₗᵢ[ℝ] Vec (d+1)}
omit [IsManifold Iₘ ∞ X] [MeasurableSpace X] in
theorem include_matches {F : ι → Select.Jet m} {G : κ → Select.Jet m}
    (h : Screen.Matches E C (synth F) K s)
    {e : ι → κ} (he : Function.Injective e) (hD : 0 ≤ D)
    (hh : ∀ i, ∃ c : ℝ, |c| ≤ D ∧ F i = c • G (e i)) :
    Screen.Matches E C (synth G) (D*K) s := by
  refine ⟨h.length,h.mass,mul_nonneg hD h.nonneg,h.tol,h.small,fun i ↦ ?_⟩
  obtain ⟨j,⟨a,ha,ha'⟩,hj⟩ := h.columns i
  choose c hc hf using hh
  let b := Function.extend e (fun i ↦ c i * a i) (0:κ → ℝ)
  have hb (i) (hi : i ∉ Set.range e) : b i = 0 :=
    Function.extend_apply' _ _ _ hi
  refine ⟨j,⟨b,?_,?_⟩,hj⟩
  · rw [←ha]
    symm
    apply Fintype.sum_of_injective e he (fun i ↦ a i • F i) (fun i ↦ b i • G i)
    · intro i hi
      rw [hb i hi,jzero_smul]
    intro i
    simp only [b,he.extend_apply,hf,smul_smul,mul_comm]
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    rw [show b (e i) = c i * a i from he.extend_apply ..,abs_mul]
    exact mul_le_mul (hc i) (ha' i) (abs_nonneg _) hD
  rw [hb i hi,abs_zero]
  exact mul_nonneg hD h.nonneg

end Recovery.Compass.Plan

end RobustWave
