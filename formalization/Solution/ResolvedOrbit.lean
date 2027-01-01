module

public import Solution.InitialRetreat

/-! Resolvents preserve smooth orbits, and energy convergence follows from strong convergence in the data space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
namespace Swing
variable {D} {f : ℝ → Lp (Vec n) 2 B.vol} (h : D.Swing f) (Y : Atlas B)


include h in
theorem inverse : D.Swing ((T) ∘ (T).adjoint ∘ f) := by
  refine ⟨(T).contDiff.comp ((T).adjoint.contDiff.comp h.smooth),fun t i ↦ ?_⟩
  simp only [Function.comp_apply]
  apply mul_left_cancel₀ (D.pos i).ne'
  rw [mul_left_comm (D.κ i) (cos _),← D.variational,← D.variational,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,D.val,h.coeff t]

include h in
theorem resolved (p : ℕ) : D.Swing ((T) ∘ resolve hB n p ∘ f) := by
  induction p with
  | zero => exact h.inverse
  | succ p ih => exact ih.inverse

theorem resolved_embed (p : ℕ) (t : ℝ) :
    Core.embed hB n ((h.resolved p).slice Y t) = resolve hB n p (f t) := by
  apply H₀.value_injective hB n
  rw [H₀.value_embed,value]
  rfl

theorem resolved_field (p : ℕ) (i : Fin n) (z : ℝ × X) :
    (h.resolved p).field Y i z = Y.paint i (resolve hB n p (f z.1)) z.2 := by
  rw [field_eq,← h.resolved_embed Y,slice,Y.realizes]

theorem resolved_norm (p : ℕ) (u : Core hB n) :
    ‖(h.resolved p).slice Y 0 - u‖ =
      ‖resolve hB n p (f 0) - Core.embed hB n u‖ := by
  rw [← h.resolved_embed Y,← map_sub,LinearIsometry.norm_map]

end Swing

open Dirichlet
variable (Y : Atlas B) (ρ : Window) (F : Lp (Vec n) 2 B.vol) (p : ℕ)

theorem softened : D.Swing ((T) ∘ resolve hB n p ∘ D.average ρ F) :=
  (D.swing_average ρ F).resolved p

theorem soft_field (i : Fin n) (z : ℝ × X) :
    (D.softened ρ F p).field Y i z =
      Y.paint i (resolve hB n p (D.average ρ F z.1)) z.2 :=
  (D.swing_average ρ F).resolved_field Y p i z

def window (j : ℕ) : Window :=
  ⟨1/((j:ℝ)+1)/2,1/((j:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

theorem window_limit : Tendsto (fun j ↦ (window j).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem soft_limit (s : ℝ) :
    Tendsto (fun j ↦ D.average (window j) F s) atTop (𝓝 (D.orbit F s)) :=
  D.average_limit window_limit F s

theorem soft_initial :
    Tendsto (fun j ↦ D.average (window j) F 0) atTop (𝓝 F) := by
  simpa only [orbit_zero] using D.soft_limit F 0

end Modes

end RobustWave
