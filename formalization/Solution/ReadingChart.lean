module

public import Solution.WallRows
public import Solution.CompatibleOdd
public import Solution.WallProfile

/-! Coordinate representation of the shifted Laplacian on an arbitrary spatial patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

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


open Waves

def MatchesAt (B : Body (d+1) X) (p : X) (P : Model (d+1)) (x : V) :=
  x ∈ (chartAt (Vec (d+1)) p).target ∧ ∀ a, Nice a → P.op (a ∘ (chartAt (Vec (d+1)) p).symm) x = Compatible.op B a ((chartAt (Vec (d+1)) p).symm x)

def reduce (Q : Operator (d+1)) : Model (d+1) where
  A i j x := Q.coeff (some i) (some j) (0,x)
  B i x := Q.drift (some i) (0,x)
  reg i j := (Q.reg (some i) (some j)).comp (contDiff_const.prodMk contDiff_id)
  smooth i := (Q.smooth (some i)).comp (contDiff_const.prodMk contDiff_id)
  symm i j := funext fun x ↦ congrFun (Q.symm (some i) (some j)) (0,x)

omit [IsManifold Iₘ ∞ X] in
theorem reduce_apply {Q : Operator (d+1)} (h : Matches Q B p (0,x))
    (hf : ContDiffAt ℝ 2 f x) :
    (reduce Q).op f x = f x - chartLap B p f x := by
  have hh (w : V) : fderiv ℝ f x w = ∑ k, w k * δ (axis k) f x := by
    conv_lhs => rw [← sum_axis w,map_sum]
    simp only [map_smul,smul_eq_mul,δ]
  have hd (i j : Fin (d+1)) : δ (axis i) (δ (axis j) f) x =
      fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := c2_second hf _ _
  have hl : ∑ k, ∑ i, ∑ j, (metric B p x)⁻¹ i j *
      (gamma B p x (axis i) (axis j) k * δ (axis k) f x) =
       ∑ i, ∑ j, ∑ k, (metric B p x)⁻¹ i j *
      (gamma B p x (axis i) (axis j) k * δ (axis k) f x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp only [Model.op,Model.high,Model.low,reduce,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,
    Pi.mul_apply,h.coeff,h.lower,Waves.principal,drift,hd,chartLap,metricTrace,spaceHess,
    hh (gamma _ _ _ _ _),smul_eq_mul,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul,
    Finset.mul_sum,mul_assoc,mul_sub,Finset.sum_sub_distrib,hl]
  ring

theorem model_exists (hB : Admissible B) (hx : x ∈ (chartAt (Vec (d+1)) p).target) :
    ∃ P, ∀ᶠ y in 𝓝 x, MatchesAt B p P y := by
  obtain ⟨Q,hQ⟩ := operator_exists hB hx
  refine ⟨reduce Q,?_⟩
  filter_upwards [hQ,(chartAt (Vec (d+1)) p).open_target.mem_nhds hx] with y hy ht
  refine ⟨ht,fun a ha ↦ ?_⟩
  rw [reduce_apply (hy 0) ((field_reg ht (ha _)).of_le (by simp)),
    Compatible.op,Pi.sub_apply,hB.lap_chart ((chartAt (Vec (d+1)) p).map_target ht) (ha _),(chartAt (Vec (d+1)) p).right_inv ht]
  rfl

end Recovery

end RobustWave
