module

public import Solution.DrivenPart
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Compactness of the response displacements in uniform norm and of the response velocities at the middle in the weak energy norm. -/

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

local instance compact_J (b : ℝ) : CompactSpace (J b) := isCompact_iff_compactSpace.mp isCompact_Icc

namespace Run
open BoundedContinuousFunction

def sectionU (R : Run hB b M n) : J b →ᵇ L :=
  mkOfCompact ⟨_,continuousOn_iff_continuous_domRestrict.mp R.wave.pos⟩

def sectionD (R : Run hB b M n) : J b →ᵇ L :=
  mkOfCompact ⟨_,continuousOn_iff_continuous_domRestrict.mp R.driven.weak.pos⟩

theorem dU_le (R S : Run hB b M n) (ht : t ∈ J b) :
    dist (R.dU t) (S.dU t) ≤ dist R.sectionD S.sectionD :=
  dist_coe_le_dist (f := R.sectionD) (g := S.sectionD) ⟨t,ht⟩

theorem u_sup (R S : Run hB b M n) (hD : 0 ≤ D)
    (h : ∀ t ∈ J b, dist (R.U t) (S.U t) ≤ D) : dist R.sectionU S.sectionU ≤ D :=
  (BoundedContinuousFunction.dist_le hD).mpr fun t ↦ h _ t.2

theorem driven_compact (R : ℕ → Run hB b M n) (h : ∀ j, (R j).size (-b) = 1) :
    IsCompact (closure (range (fun j ↦ (R j).sectionD))) := by
  obtain ⟨K,hK,h₁⟩ := (H₀.compact hB n).image_closedBall_subset_compact (allowance b M)
  refine arzela_ascoli K hK _ ?_ ?_
  · rintro _ t ⟨j,rfl⟩
    exact h₁ ⟨(R j).y₁ t,Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact ((R j).driven_bounds (h j) t.2).1),rfl⟩
  apply Metric.equicontinuous_of_continuity_modulus (fun s ↦ allowance b M * s)
    (by simpa using! (continuous_const.mul continuous_id :
      Continuous (fun s : ℝ ↦ allowance b M * s)).tendsto 0)
  rintro s t ⟨_,j,rfl⟩
  exact (R j).response_lip (h j) t.2 s.2

theorem compact_adjoint_seq {f : ℕ → Lp (Vec n) 2 B.vol} (hB : Admissible B)
    (h : ∀ j, ‖f j‖ ≤ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq (fun j ↦ (H₀.value hB n).adjoint (f (φ j))) := by
  let Q := H₀.value hB n
  have hc : IsCompactOperator (Q.comp Q.adjoint) := (H₀.compact hB n).comp_clm Q.adjoint
  obtain ⟨K,hK,h₁⟩ := hc.image_closedBall_subset_compact D
  have hm (j) : Q (Q.adjoint (f j)) ∈ K :=
    h₁ ⟨f j,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h j),rfl⟩
  obtain ⟨y,_,φ,hφ,hg⟩ := hK.tendsto_subseq hm
  refine ⟨φ,hφ,Metric.cauchySeq_iff.mpr ?_⟩
  intro ε hε
  have hp : 0 ≤ D := (norm_nonneg _).trans (h 0)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε^2 / (2*D+1)) (by positivity)
  refine ⟨N,fun i hi j hj ↦ ?_⟩
  have hd := (lt_div_iff₀ (by positivity : 0 < 2*D+1)).mp (hN i hi j hj)
  simp only [Function.comp_apply,dist_eq_norm,← map_sub] at hd
  change dist (Q.adjoint (f (φ i))) (Q.adjoint (f (φ j))) < ε
  rw [dist_eq_norm,← map_sub]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [← real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_left]
  refine (real_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_right
    (le_trans (norm_sub_le _ _) (add_le_add (h _) (h _))) (norm_nonneg _)).trans_lt ?_)
  linarith [norm_nonneg (Q (Q.adjoint (f (φ i)-f (φ j))))]

theorem extract (R : ℕ → Run hB b M n) (h : ∀ j, (R j).size (-b) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun j ↦ (R (φ j)).sectionD) ∧
      CauchySeq (fun j ↦ (R (φ j)).dZ 0) := by
  have h₀ : 0 ∈ J b := ⟨neg_nonpos.mpr (R 0).hb.le,(R 0).hb.le⟩
  obtain ⟨_,_,ψ,hψ,h₁⟩ := (driven_compact R h).tendsto_subseq
    (fun j ↦ subset_closure (mem_range_self j))
  obtain ⟨φ,hφ,h₂⟩ := compact_adjoint_seq (f := fun j ↦ (R (ψ j)).p₁ 0)
    hB (fun j ↦ ((R (ψ j)).driven_bounds (h _) h₀).2)
  exact ⟨ψ ∘ φ,hψ.comp hφ,(h₁.comp hφ.tendsto_atTop).cauchySeq,h₂⟩

end Run

end Endpoint

end RobustWave
