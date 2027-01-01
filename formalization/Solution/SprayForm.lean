module

public import Solution.FlightDerivative

/-! A smooth bilinear map representing the contracted Christoffel symbols, and the vanishing first variation of the acceleration at zero speed. -/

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


abbrev Force (d : ℕ) := Vec d →L[ℝ] Vec d →L[ℝ] Vec d

def cell (i j : Fin d) (v : Vec d) : Force d :=
  (EuclideanSpace.proj i).smulRight ((EuclideanSpace.proj j).smulRight v)

def Γ (B : Body d X) (p : X) (x : Vec d) : Force d :=
  let dg := fun i j k ↦ fderiv ℝ (fun a ↦ metric B p a j k) x (axis i)
  ∑ i, ∑ j, ∑ k, ∑ l, ((metric B p x)⁻¹ k l *
    (dg i j l + dg j i l - dg l i j) / 2) • cell i j (axis k)

theorem gamma_eq (B : Body d X) (p : X) (x u v : Vec d) :
    gamma B p x u v = Γ B p x u v := by
  simp only [gamma,Γ,cell,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [show EuclideanSpace.proj i u = u i from rfl,
    show EuclideanSpace.proj j v = v j from rfl,smul_smul]
  congr 1
  ring

theorem gamma_scale (B : Body d X) (p : X) (x v : Vec d) (s : ℝ) :
    gamma B p x (s • v) (s • v) = s • s • gamma B p x v v := by
  simp only [gamma_eq,map_smul,smul_apply]

theorem cell_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec d → ℝ} (hf : SmAt f x) (v : F) : SmAt (fun z ↦ f z • v) x :=
  hf.smul contDiffAt_const

variable [IsManifold (Iₑ d) ∞ X]

set_option synthInstance.maxHeartbeats 125000 in
theorem force_smooth (hB : Admissible B) (hx : x ∈ (chartAt (Vec d) p).target) :
    SmAt (Γ B p) x := by
  have hd (i j k : Fin d) : SmAt
      (fun z ↦ fderiv ℝ (fun r ↦ metric B p r j k) z (axis i)) x :=
    ((hB.metric_smooth hx j k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  unfold Γ
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    ContDiffAt.sum fun l _ ↦ ?_
  exact cell_smooth (F:=Force d) (((hB.inverse_smooth hx k l).mul
    (((hd i j l).add (hd j i l)).sub (hd l i j))).div_const 2) (cell i j (axis k))

set_option synthInstance.maxHeartbeats 125000 in
theorem acceleration_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {a b : E → Vec d} (ha : SmAt a z) (hb : SmAt b z) (hB : Admissible B)
    (hx : a z ∈ (chartAt (Vec d) p).target) (hv : b z = 0) :
    HasFDerivAt (fun t ↦ -gamma B p (a t) (b t) (b t)) (0 : E →L[ℝ] Vec d) z := by
  have h := (((force_smooth hB hx).comp z ha).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hb.differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((h.clm_apply h₁).clm_apply h₁).fun_neg
  simp only [hv,map_zero,ContinuousLinearMap.zero_comp,add_zero,neg_zero,Function.comp_apply] at h₂
  simp only [gamma_eq]
  exact h₂

end Rays

end RobustWave
