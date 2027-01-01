module

public import Solution.CauchyData

/-! Bochner calculus on each prefix and subtraction of two weak or energy systems, including independent forcing terms. -/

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


section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p q : ℝ → G}

omit [NormedSpace ℝ G] in
theorem prefix_integrable (ht : t ∈ J b) (hp : ContinuousOn p (J b)) :
    Integrable p (volume.restrict (Icc (-b) t)) :=
  (hp.mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc

theorem past_sub (ht : t ∈ J b) (hp : Integrable p 𝕞) (hq : Integrable q 𝕞) :
    past b (p-q) t = past b p t - past b q t :=
  integral_sub (hp.mono_measure (prefix_measure_le ht)) (hq.mono_measure (prefix_measure_le ht))

theorem past_sub_cont (ht : t ∈ J b) (hp : ContinuousOn p (J b)) (hq : ContinuousOn q (J b)) :
    past b (p-q) t = past b p t - past b q t :=
  integral_sub (prefix_integrable ht hp) (prefix_integrable ht hq)

theorem past_map [CompleteSpace G] [CompleteSpace E]
    (ht : t ∈ J b) (hp : ContinuousOn p (J b)) (A : G →L[ℝ] E) :
    past b (A ∘ p) t = A (past b p t) :=
  A.integral_comp_comm (prefix_integrable ht hp)

end

theorem WeakSystem.sub {V F' : ℝ → Lp (Vec n) 2 B.vol}
    (h : WeakSystem hB b U Z F) (h' : WeakSystem hB b V Y F') :
    WeakSystem hB b (U-V) (Z-Y) (F-F') := by
  refine ⟨h.pos.sub h'.pos,h.vel.sub h'.vel,h.source.sub h'.source,fun t ht ↦ ?_,fun t ht ↦ ?_⟩
  · rw [past_sub_cont ht h.vel h'.vel,← h.first t ht,← h'.first t ht,
      ← map_sub,Pi.sub_apply,Pi.sub_apply]
    exact congrArg (T).adjoint (by abel)
  have : IsFiniteMeasure 𝕞 := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  rw [past_sub_cont ht h.pos h'.pos,past_sub ht (h.source.integrable (by norm_num))
    (h'.source.integrable (by norm_num)),Pi.sub_apply,Pi.sub_apply]
  conv_lhs => rw [h.second t ht,h'.second t ht,← map_sub]
  simp only [map_sub]
  abel

theorem EnergySystem.sub {F' : ℝ → Lp (Vec n) 2 B.vol}
    (h : EnergySystem hB b Y P F) (h' : EnergySystem hB b Z U F') :
    EnergySystem hB b (Y-Z) (P-U) (F-F') := by
  refine ⟨h.pos.sub h'.pos,h.vel.sub h'.vel,?_⟩
  convert! h.weak.sub h'.weak using 1 <;> ext1 r <;> simp

end RobustWave
