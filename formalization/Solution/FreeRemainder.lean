module

public import Solution.DrivenCompact

/-! Observation of differences of the free remainders. A representative-independent estimate in terms of the two actual observations and the uniform response distance. -/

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

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

namespace Run
open Traj
variable (R : Run hB b M n)

variable (S : Run hB b M n)

def residual : Run hB b 0 n :=
  ⟨R.hb,le_rfl,0,zero_inBall le_rfl,R.Y-R.y₁-(S.Y-S.y₁),R.P-R.p₁-(S.P-S.p₁),0,
    by simpa using R.freeSystem.sub S.freeSystem,by
      filter_upwards with t
      exact (Lp.coeFn_zero _ _ _).symm⟩

theorem diff_u (t : ℝ) :
    (R.residual S).U t = (R.U t-S.U t) - (R.dU t-S.dU t) := by
  simp only [residual,U,dU,Function.comp_apply,Pi.sub_apply,map_sub]
  abel

theorem diff_z (t : ℝ) :
    (R.residual S).Z t = (R.Z t-S.Z t) - (R.dZ t-S.dZ t) := by
  simp only [residual,Z,dZ,Function.comp_apply,Pi.sub_apply,map_sub]
  abel

theorem diff_pay (W : Set (ℝ × X)) :
    (R.residual S).pay W ≤ dist R.sectionD S.sectionD * rootDuration b +
      (R.pay W + S.pay W) := by
  apply le_trans _ (add_le_add (le_refl _) (l2_sub_triangle
    (R.path.1.restrict W) (S.path.1.restrict W)))
  refine (R.residual S).path.region_bound (R.path.sub S.path) hB.volumeFacts R.start_time.2
    dist_nonneg (R.residual S).repr (K := R.U-S.U) ?_ ?_
  · exact fun t ht ↦ ((R.repr t ht).sub (S.repr t ht)).trans (Lp.coeFn_sub _ _).symm
  intro t ht
  rw [dist_eq_norm,R.diff_u,Pi.sub_apply,sub_right_comm,sub_self,zero_sub,norm_neg,← dist_eq_norm]
  exact R.dU_le S ht

theorem diff_size {C : ℝ} (hc : 0 < C)
    (he : XEstimate B b W (0 : Potential X n) C) (ht : t ∈ J b) :
    (R.residual S).size t ≤ shortFactor b 0 * C *
      (dist R.sectionD S.sectionD * rootDuration b + (R.pay W + S.pay W)) := by
  let L₁ := R.residual S
  obtain ⟨v,hv,hm⟩ := L₁.realized
  have hl := he _ _ hv
  rw [(hm _ R.start_time).2.2] at hl
  rw [mul_assoc]
  exact (L₁.size_to R.start_time ht).trans (mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left (R.diff_pay S _) hc.le)) (shortFactor_nonneg _ _))

theorem diff_frame (ht : t ∈ J b) :
    dist (R.U t) (S.U t) ≤ (R.residual S).size t + dist R.sectionD S.sectionD ∧
      dist (R.Z t) (S.Z t) ≤ (R.residual S).size t + dist (R.dZ t) (S.dZ t) := by
  constructor
  · rw [dist_eq_norm]
    apply le_trans (norm_le_norm_sub_add _ (R.dU t-S.dU t))
    rw [← R.diff_u,← dist_eq_norm (R.dU t)]
    exact add_le_add ((R.residual S).pos_le t) (R.dU_le S ht)
  rw [dist_eq_norm]
  apply le_trans (norm_le_norm_sub_add _ (R.dZ t-S.dZ t))
  rw [← R.diff_z,← dist_eq_norm (R.dZ t)]
  exact add_le_add ((R.residual S).vel_le t) le_rfl

end Run

end Endpoint

end RobustWave
