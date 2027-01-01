module

public import Solution.LocalRegularity
public import Solution.OddApprox
public import Solution.RestrictConvergence

/-! The two approximations agree in L² on the bounded patch, despite being constructed on different ambient sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

local notation "D" => Wkp (volume : Measure V) ⊤ 2 2
variable {U : ℕ → Core hB n}

omit [T2Space X] [BorelSpace X] in
theorem Piece.compare_limit (C : Piece B) (i : Fin n)
    {w : W1p0 volume (upper m) 2} {z : ℕ → D} {Z : D} {g : ℕ → V → ℝ}
    (hw : Tendsto (fun j ↦ C.full i (U j)) atTop (𝓝 w)) (hz : Tendsto z atTop (𝓝 Z))
    (he : Wkp.value 2 Z =ᵐ[volume.restrict (upper m)] W1p.value w.val)
    (hg : ∀ j, Wkp.value 2 (z j) =ᵐ[volume] g j) :
    (∀ j, MemLp (g j - C.localize i (U j).rep) 2 (volume.restrict C.Ω)) ∧
    Tendsto (fun j ↦ l2 (volume.restrict C.Ω) (g j - C.localize i (U j).rep)) atTop (𝓝 0) := by
  have h₁ : (volume : Measure V).restrict C.Ω ≤ volume.restrict (⊤ : Opens V) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr (le_top : C.Ω ≤ ⊤)) le_rfl
  have h₂ : (volume : Measure V).restrict C.Ω ≤ volume.restrict (upper m) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr C.le_upper) le_rfl
  have hp : Tendsto (fun j ↦ Wkp.value 2 (z j)) atTop (𝓝 (Wkp.value 2 Z)) := by
    simp_rw [← Wkp.valueL_apply]
    exact ((Wkp.valueL 2).continuous.tendsto Z).comp hz
  have hq := (W1p0.valueL.continuous.tendsto w).comp hw
  simp only [Function.comp_def,W1p0.valueL_apply] at hq
  exact l2_restricted_compare h₁ h₂ hp hq (fun j ↦ ae_restrict_of_ae (hg j))
    (fun j ↦ C.full_value i (U j)) (he.filter_mono (ae_mono h₂))

variable [SecondCountableTopology X]

theorem Piece.approx_limit (F : Lp (Vec n) 2 B.vol)
    (hU : Tendsto (fun j ↦ Core.embed hB n (U j)) atTop (𝓝 ((H₀.value hB n).adjoint F)))
    (C : Piece B) (i : Fin n) :
    ∃ (z : ℕ → D) (g : ℕ → V → ℝ) (M : ℝ),
      (∀ j, ContDiff ℝ ∞ (g j) ∧ (∀ x : V, x 0 = 0 → g j x = 0) ∧
        Wkp.value 2 (z j) =ᵐ[volume] g j) ∧ (∀ j, ‖z j‖ ≤ M) ∧
      (∀ j, MemLp (g j - C.localize i (U j).rep) 2 (volume.restrict C.Ω)) ∧
      Tendsto (fun j ↦ l2 (volume.restrict C.Ω) (g j - C.localize i (U j).rep))
        atTop (𝓝 0) := by
  obtain ⟨w,W,hw,hW⟩ := C.regular_limit F hU i
  obtain ⟨Z,z,g,he,hz,hg⟩ := dirichlet_approx hW
  obtain ⟨M,hM⟩ := hz.norm.bddAbove_range
  exact ⟨z,g,M,hg,fun j ↦ hM (mem_range_self _),C.compare_limit i hw hz he (fun j ↦ (hg j).2.2)⟩

end RobustWave
