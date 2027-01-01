module

public import Solution.SampleMap

/-! Local controllability from one covering station. A single coefficient motion undoes the normalization and the weight of its column. -/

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

variable {S : Station P} {K L : ℝ}

theorem beam_makes (hz : P.Active z) (hS : S ∈ Q.localSet z) (hn : S.near Q z)
    (i : ColumnIndex d) :
    Makes (Q.matrix z) (Q.H z / Q.side S.c) (jet ((S.pencil Q).wave i) z) := by
  let j : Q.keys z := ⟨(S,i),Finset.mem_product.mpr ⟨hS,Finset.mem_univ _⟩⟩
  have hh := Q.H_pos hz
  have hp := Q.side_pos S.c
  have h := (makes_one (fun k : Q.keys z ↦ samples (Q.atom k) Q.H z) j).smul
    (Q.H z / Q.side S.c)
  rw [abs_of_pos (div_pos hh hp),mul_one] at h
  have hs : Sm ((S.pencil Q).wave i) := by
    unfold Pencil.wave
    split
    · exact sinWave_reg _
    · exact cosWave_reg _
  change Makes (Q.matrix z) _ (_ • samples (S.column Q i) Q.H z) at h
  rw [samples,jet_congr (hn.column i),jet_smul hs,smul_smul,smul_smul,
    show Q.H z / Q.side S.c * (Q.H z)⁻¹ * Q.side S.c = 1 by field_simp,one_smul] at h
  exact h

def motionCost (z : Flat d) (S : Station P) :=
  liftCost d (10*(Arc.recovery (S.pencil Q).r * (2*(Q.H z / Q.side S.c))))

theorem control (hz : P.Active z) (hS : S ∈ Q.localSet z) (hn : S.near Q z)
    (hc : Q.motionCost z S ≤ L) (hm : Q.N^2 ≤ L)
    (hb : ∀ u ∈ cube (Index P), ‖Q.sampleAt z u‖ ≤ L)
    (hs : ((Q.keys z).card:ℝ) ≤ K) (hf : fee L ≤ K) :
    Control K (Q.readAt z) := by
  have hp := (S.pencil Q).actual (div_pos (Q.H_pos hz) (Q.side_pos S.c)).le z
    (Q.beam_makes hz hS hn)
  have hu (v) (hv : v ∈ cube (Q.keys z)) : ‖Q.chart z v‖ ≤ L := by
    obtain ⟨u,hu,rfl⟩ := Q.extend_cube hv
    rw [← Q.factors hz.2]
    exact hb u hu
  obtain ⟨D⟩ := hp.lift hc (Q.chart_cont z) hu (Q.chart_sub z)
  have hM : |-((S.pencil Q).N^2)| ≤ L := by rw [abs_neg,abs_of_nonneg (sq_nonneg _)]; exact hm
  refine ⟨Q.keys z,hs,fun v ↦ reading (Q.chart z v),?_,(D.drive P.dim hM).relax hf⟩
  intro u
  rw [readAt,Q.factors hz.2]

end Batch

end Packet

end RobustWave
