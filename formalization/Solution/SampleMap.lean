module

public import Solution.CoreSafety

/-! The actual normalized two-jet is affine on a finite coefficient cube. Its reading gives the four-generator size for the frozen flat operator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront Module
namespace Batch
variable (Q : Batch P)

variable (z : Flat d)
def sampleAt (u : Coeff P) := samples (Q.trial u) Q.H z
def readAt (u : Coeff P) := reading (Q.sampleAt z u)
def matrix := synth (fun i : Q.keys z ↦ samples (Q.atom i) Q.H z)
def chart (v : Q.keys z → ℝ) := samples Q.inner Q.H z + Q.matrix z v

theorem chart_cont : Continuous (Q.chart z) :=
  continuous_const.add (Q.matrix z).continuous_of_finiteDimensional

theorem chart_sub (v w : Q.keys z → ℝ) :
    Q.chart z v - Q.chart z w = Q.matrix z (v-w) := by
  rw [map_sub,chart,chart]; abel

variable {z}

theorem factors (hz : 0 < P.h z) (u : Coeff P) :
    Q.sampleAt z u = Q.chart z ((Q.keys z).restrict u) := by
  let A := Q.keys z
  let F := fun j ↦ u j • Q.atom j
  have hs (j) (_ : j ∈ A) : Sm (F j) := contDiff_const.smul (Q.atom_reg j)
  have h : jet (Q.trial u) z = jet Q.inner z + ∑ j ∈ A, u j • jet (Q.atom j) z := by
    rw [jet_congr (Q.trial_model u hz),model,jet_add Q.inner_reg (sm_sum hs),jet_sum hs]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ jet_smul (Q.atom_reg j) _ z
  have hh : Q.matrix z (A.restrict u) = ∑ j ∈ A, u j • samples (Q.atom j) Q.H z :=
    Finset.sum_coe_sort A (fun j ↦ u j • samples (Q.atom j) Q.H z)
  rw [sampleAt,samples,h,smul_add,Finset.smul_sum,chart,hh]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

theorem extend_cube {v : Q.keys z → ℝ} (hv : v ∈ cube (Q.keys z)) :
    ∃ u ∈ cube (Index P), (Q.keys z).restrict u = v := by
  classical
  let u (i : Index P) := if h : i ∈ Q.keys z then v ⟨i,h⟩ else 0
  refine ⟨u,in_cube.mpr (fun i ↦ ?_),?_⟩
  · unfold u
    split
    · exact in_cube.mp hv _
    · exact ⟨le_rfl,zero_le_one⟩
  · funext i
    exact dite_eq_left i.property

theorem size_at (hz : 0 < P.h z) (u : Coeff P) (Ω : Set (Vec d)) :
    (Q.readAt z u).size = size (flat Ω) (Q.trial u) Q.H z := by
  have he := Q.trial_model u hz
  have hq := G_germ (flat Ω) he he
  have hs := G_germ (flat Ω) he hq
  have ht := G_germ (flat Ω) hq hq
  rw [readAt,sampleAt,show samples (Q.trial u) Q.H z = samples (Q.model u z) Q.H z by
    rw [samples,samples,jet_congr he],size_eq (Q.model_reg u z) Ω]
  simp only [size,Lorentz.Repair.S,Z,Lorentz.Repair.Q,Pi.add_apply,Pi.div_apply,Pi.pow_apply,he.eq_of_nhds,
    hq.eq_of_nhds,hs.eq_of_nhds,ht.eq_of_nhds]

end Batch

end Packet

end RobustWave
