module

public import Solution.CenterJets

/-! Metric differentiation over a projection from the two endpoint coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}


def left (d : ℕ) := ContinuousLinearMap.fst ℝ (Vec d) (Vec d)
def right (d : ℕ) := ContinuousLinearMap.snd ℝ (Vec d) (Vec d)

def linc (d : ℕ) := ContinuousLinearMap.inl ℝ (Vec d) (Vec d)
def rinc (d : ℕ) := ContinuousLinearMap.inr ℝ (Vec d) (Vec d)

def nabla (B : Body d X) (p : X) (π₀ : Phase d →L[ℝ] Vec d)
    (U : Phase d → Vec d) (a : Phase d) : Phase d →L[ℝ] Vec d :=
  fderiv ℝ U a + (Γ B p (π₀ a) (U a)).comp π₀

variable {π₀ : Phase d →L[ℝ] Vec d} {U V : Phase d → Vec d} {a : Phase d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem nabla_apply (ha : π₀ a ∈ (chartAt (Vec d) p).target) (U : Phase d → Vec d)
    (c : Phase d) : nabla B p π₀ U a c =
    gamma B p (π₀ a) (π₀ c) (U a) + fderiv ℝ U a c := by
  rw [nabla,add_apply,ContinuousLinearMap.comp_apply,←gamma_eq,hB.gamma_symm ha,add_comm]

theorem nabla_reg (ha : π₀ a ∈ (chartAt (Vec d) p).target) (hU : SmAt U a) :
    SmAt (nabla B p π₀ U) a :=
  (hU.fderiv_right (m:=∞) (by simp)).add
    ((((force_smooth hB ha).comp a π₀.contDiff.contDiffAt).clm_apply hU).clm_comp
      contDiffAt_const)

omit [IsManifold (Iₑ d) ∞ X] in
theorem metric_reg (ha : π₀ a ∈ (chartAt (Vec d) p).target)
    (hU : SmAt U a) (hV : SmAt V a) :
    SmAt (fun b ↦ gForm B p (π₀ b) (U b) (V b)) a :=
  (((hB.form_smooth ha).comp a π₀.contDiff.contDiffAt).clm_apply hU).clm_apply hV

theorem metric_df (ha : π₀ a ∈ (chartAt (Vec d) p).target) (hU : SmAt U a) (hV : SmAt V a)
    (c : Phase d) : fderiv ℝ (fun b ↦ gForm B p (π₀ b) (U b) (V b)) a c =
      gForm B p (π₀ a) (nabla B p π₀ U a c) (V a) +
      gForm B p (π₀ a) (U a) (nabla B p π₀ V a c) := by
  have he := pairing_rate hB (along π₀.contDiff.contDiffAt (x:=a) c)
    (along hU c) (along hV c) (p:=p) (by simpa using ha)
  have hh := (along (metric_reg hB ha hU hV) c).unique he
  rw [nabla_apply hB ha,nabla_apply hB ha]
  simpa only [zero_smul,add_zero,π₀.hasFDerivAt.fderiv] using hh

theorem momentum_df (ha : π₀ a ∈ (chartAt (Vec d) p).target) (hU : SmAt U a)
    (v : Vec d) (c : Phase d) : fderiv ℝ (fun b ↦ gForm B p (π₀ b) (U b) v) a c =
      gForm B p (π₀ a) (nabla B p π₀ U a c) v +
      gForm B p (π₀ a) (U a) (gamma B p (π₀ a) (π₀ c) v) := by
  rw [metric_df hB ha hU contDiffAt_const,nabla_apply hB ha (fun _ ↦ v),fderiv_const_apply,
    zero_apply, add_zero]

end Rays

end RobustWave
