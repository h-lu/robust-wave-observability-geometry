module

public import Solution.GradientDifference
public import Mathlib.Topology.MetricSpace.Completion

/-! The gradient length extends to a nonlinear contraction on H¹₀. Its norm and the displacement norm recover the original completion norm. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

omit [IsManifold (Iₑ d) ∞ X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
    [TopologicalSpace X] [NormedSpace ℝ E] in
theorem l2_dist {μ : Measure X} {u v : X → E} {p q : Lp E 2 μ}
    (hp : u =ᵐ[μ] p) (hq : v =ᵐ[μ] q) : l2 μ (u-v) = dist p q := by
  rw [dist_eq_norm]
  exact l2_norm_of_rep ((hp.sub hq).trans (Lp.coeFn_sub _ _).symm)

namespace Core

def len (hB : Admissible B) (n : ℕ) (u : Core hB n) : Lp ℝ 2 B.vol :=
  (u.test.memLp_gradSize hB).toLp _

omit [SecondCountableTopology X] in
theorem len_ae (u : Core hB n) : len hB n u =ᵐ[B.vol] gradSize B u.rep :=
  (u.test.memLp_gradSize hB).coeFn_toLp

theorem len_lip (hB : Admissible B) (n : ℕ) : LipschitzWith 1 (len hB n) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,← l2_dist u.len_ae.symm v.len_ae.symm,dist_eq_norm,norm_eq]
  have h := l2_dominated (((u.test.memLp_gradSize hB).sub
    (v.test.memLp_gradSize hB)).aestronglyMeasurable) ((u-v).test.memLp_gradSize hB)
    (C := 1) zero_le_one (.of_forall fun x ↦ by
      rw [one_mul]
      exact (gradSize_sub_le u.test v.test x).trans (le_abs_self _))
  rw [one_mul] at h
  exact h.trans (h1_dom_grad _ _)

theorem grad_dist_le (u v : Core hB n) :
    l2 B.vol (gradSize B (u.rep-v.rep)) ≤ dist (embed hB n u) (embed hB n v) := by
  rw [dist_eq_norm,← map_sub,LinearIsometry.norm_map,norm_eq]
  exact h1_dom_grad _ _

end Core

namespace H₀

def len (hB : Admissible B) (n : ℕ) : H₀ hB n → Lp ℝ 2 B.vol :=
  UniformSpace.Completion.extension (Core.len hB n)

theorem len_lip (hB : Admissible B) (n : ℕ) : LipschitzWith 1 (len hB n) :=
  (Core.len_lip hB n).completion_extension

@[simp] theorem len_embed (u : Core hB n) : len hB n (embed hB n u) = Core.len hB n u :=
  UniformSpace.Completion.extension_coe (Core.len_lip hB n).uniformContinuous u

theorem energy_decomp (y : H) : ‖y‖^2 = ‖T y‖^2 + ‖len hB n y‖^2 := by
  refine ind y (isClosed_eq (continuous_id.norm.pow 2) (((T).continuous.norm.pow 2).add
    ((len_lip hB n).continuous.norm.pow 2))) fun v ↦ ?_
  simp only [Pi.pow_apply,id_eq,Pi.add_apply,LinearIsometry.norm_map,norm_eq,value_embed,
    len_embed,valL_norm,← l2_norm_of_rep v.len_ae.symm,h1]
  exact Real.sq_sqrt (by positivity)

theorem value_lip (hB : Admissible B) (n : ℕ) : LipschitzWith 1 (value hB n) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact value_le _

end H₀

end RobustWave
