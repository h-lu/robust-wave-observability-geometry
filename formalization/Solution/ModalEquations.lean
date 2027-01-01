module

public import Solution.HilbertWaves

/-! Exact scalar equations for the coefficients of every weak wave, with the original unshifted eigenvalue κ − 1, including zero. -/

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
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

structure Oscillator (b k : ℝ) (x v f : ℝ → ℝ) : Prop where
  x_cont : ContinuousOn x (J b)
  v_cont : ContinuousOn v (J b)
  source : MemLp f 2 (Measure.restrict (volume : Measure ℝ) (J b))
  first : ∀ t ∈ J b, x t - x (-b) = past b v t
  second : ∀ t ∈ J b, v t - v (-b) = (1-k) * past b x t - past b f t

theorem past_inner_left {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {f : ℝ → G} (ht : t ∈ J b) (hf : Integrable f 𝕞) (c : G) :
    past b (fun r ↦ ⟪c,f r⟫) t = ⟪c,past b f t⟫ :=
  integral_inner (hf.mono_measure (prefix_measure_le ht)) _

theorem past_coeff {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {f : ℝ → G} (ht : t ∈ J b) (hf : ContinuousOn f (J b)) (c : G) :
    past b (fun r ↦ ⟪c,f r⟫) t = ⟪c,past b f t⟫ :=
  past_inner_left ht (hf.integrableOn_compact isCompact_Icc) c

namespace Modes
variable (D : Modes hB n)

theorem weak_modal (h : WeakSystem hB b U Z F) (i : D.idx) :
    Oscillator b (D.κ i) (fun t ↦ ⟪D.b i,U t⟫) (fun t ↦ ⟪D.U i,Z t⟫)
      (fun t ↦ ⟪D.b i,F t⟫) := by
  refine ⟨continuousOn_const.inner h.pos,continuousOn_const.inner h.vel,
    h.source.const_inner (D.b i),fun t ht ↦ ?_,fun t ht ↦ ?_⟩
  · rw [past_coeff ht h.vel,← h.first t ht,ContinuousLinearMap.adjoint_inner_right,D.val,
      inner_sub_right]
  have : IsFiniteMeasure 𝕞 := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have he := D.variational i ((T).adjoint (past b U t - past b F t) - (Z t - Z (-b)))
  rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,D.val,
    inner_sub_right,inner_sub_right,← h.second t ht] at he
  rw [past_coeff ht h.pos,past_inner_left ht (h.source.integrable (by norm_num))]
  linarith only [he]

theorem U_pair (i : D.idx) (z : H) : ⟪D.U i,z⟫ = D.freq i * ⟪D.a i,z⟫ := by
  rw [D.variational,D.a_pair,← mul_assoc,← sq,D.freq_sq]

theorem energy_modal (h : WeakSystem hB b (T ∘ Y) ((T).adjoint ∘ P) F) (i : D.idx) :
    Oscillator b (D.κ i) (fun t ↦ ⟪D.b i,T (Y t)⟫) (fun t ↦ ⟪D.b i,P t⟫)
      (fun t ↦ ⟪D.b i,F t⟫) := by
  simpa only [Function.comp_apply,ContinuousLinearMap.adjoint_inner_right,D.val] using
    D.weak_modal h i

end Modes

end RobustWave
