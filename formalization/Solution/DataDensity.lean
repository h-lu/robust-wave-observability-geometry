module

public import Solution.ModeData

/-! Simultaneous approximation of both initial values and an arbitrary square-integrable Hilbert-valued forcing by smooth Dirichlet fields. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {F : ℝ → Lp (Vec n) 2 B.vol} {Z : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

namespace Traj
variable (f g : Traj hB n)

theorem dense_data (b : ℝ) :
    DenseRange (data hB b n) := by
  obtain ⟨D⟩ := modes_nonempty hB n
  let S := attainable hB b n
  have hS := attainable_closed hB b n
  let L₁ : H →L[ℝ] CauchyData hB b n := ContinuousLinearMap.inl ℝ _ _
  let L₂ : L →L[ℝ] CauchyData hB b n := (ContinuousLinearMap.inr ℝ _ _).comp
    (ContinuousLinearMap.inl ℝ _ _)
  let L₃ : TimeL2 b L →L[ℝ] CauchyData hB b n := (ContinuousLinearMap.inr ℝ _ _).comp
    (ContinuousLinearMap.inr ℝ _ _)
  have h₁ (y : H) : (y,(0 : L),(0 : TimeL2 b L)) ∈ S := by
    refine closed_basis_mem S hS D.a L₁ ?_ y
    intro i
    change (D.a i,(0 : L),(0 : TimeL2 b L)) ∈ S
    rw [D.a_eq,Modes.normal]
    simpa only [zero_smul] using mode_free D i b (D.freq i)⁻¹ 0
  have h₂ (v : L) : ((0 : H),v,(0 : TimeL2 b L)) ∈ S := by
    refine closed_basis_mem S hS D.b L₂ ?_ v
    intro i
    change ((0 : H),D.b i,(0 : TimeL2 b L)) ∈ S
    simpa only [zero_smul,one_smul] using mode_free D i b 0 1
  have h₃ (F : TimeL2 b L) : ((0 : H),(0 : L),F) ∈ S := by
    refine closed_time_mem S hS D.b L₃ ?_ F
    intro i q hq
    change ((0 : H),(0 : L),timeTensor b L (timeProfile b hq) (D.b i)) ∈ S
    simpa only [zero_smul] using mode_data D i hq b 0 0
  rintro ⟨y,v,F⟩
  change (y,v,F) ∈ S
  simpa using S.add_mem (S.add_mem (h₁ y) (h₂ v)) (h₃ F)

theorem approximate (Y : H) (P : L) (F : TimeL2 b L) :
    ∃ f : ℕ → Traj hB n, Tendsto (fun j ↦ data hB b n (f j)) atTop (𝓝 (Y,P,F)) := by
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp (dense_data (hB := hB) (n := n) b (Y,P,F))
  choose f hf using hu
  exact ⟨f,h.congr fun j ↦ (hf j).symm⟩

end Traj

end RobustWave
