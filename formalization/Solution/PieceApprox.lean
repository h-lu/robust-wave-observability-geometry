module

public import Solution.ShiftControl
public import Solution.PieceLimit
public import Solution.GraphApprox

/-! One piece of the Dirichlet resolvent admits a test sequence with the prescribed value limit and bounded shifted Laplacian. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

variable [SecondCountableTopology X]
open Core

namespace Plateau
variable (R : Plateau C)

omit [SecondCountableTopology X] in
theorem error_norm (i : Fin n) (v : Core hB n) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y : V, y 0 = 0 → f y = 0) :
    ‖valL hB n (axisTest hB i (R.smooth hf) (fun _ hx ↦ R.push_zero hB hz hx)) -
       C.part i v‖ = l2 B.vol (R.push (f - C.localize i v.rep)) := by
  let t := axisTest hB i (R.smooth hf) (fun _ hx ↦ R.push_zero hB hz hx)
  have he : ⇑(valL hB n t - C.part i v) =ᵐ[B.vol] t.rep - C.chunk i v.rep :=
    (Lp.coeFn_sub _ _).trans (t.valL_ae.sub (C.part_ae i v))
  rw [← l2_norm_of_rep he.symm,R.push_sub,R.push_localize]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (t.test.1.continuous.sub (C.chunk_cont i v.test)).aestronglyMeasurable
    ((R.smooth hf).continuous.sub
      (C.reg.mul (compReal_smooth i v.test.1)).continuous).aestronglyMeasurable
    (.of_forall fun x ↦ ?_))
  simp only [Pi.sub_apply,t,axisTest_rep,onAxis,Piece.chunk,← sub_smul,norm_smul,
    Piece.norm_unit_axis,mul_one,Pi.mul_apply,compReal]
  rfl

omit [SecondCountableTopology X] in
theorem push_error (hB : Admissible B) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ C.K, areaFactor B C.P.ψ y ≤ M)
    (i : Fin n) (v : Core hB n) (hf : ContDiff ℝ ∞ f)
    (hl : MemLp (f - C.localize i v.rep) 2 (volume.restrict C.Ω)) :
    l2 B.vol (R.push (f - C.localize i v.rep)) ≤
      Real.sqrt M * l2 (volume.restrict C.Ω) (f - C.localize i v.rep) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _ _))
  rw [mul_pow,Real.sq_sqrt hM]
  apply R.push_norm hB h _ hl
  rw [R.push_sub,R.push_localize]
  exact (R.smooth hf).continuous.sub (C.reg.mul (compReal_smooth i v.test.1)).continuous

end Plateau

theorem Piece.graph_part (F : Lp (Vec n) 2 B.vol) {U : ℕ → Core hB n}
    (hU : Tendsto (fun j ↦ embed hB n (U j)) atTop (𝓝 ((H₀.value hB n).adjoint F)))
    (C : Piece B) (i : Fin n) : GraphApprox hB (fun j ↦ C.part i (U j)) := by
  obtain ⟨R⟩ := C.plateau
  obtain ⟨z,g,M,hg,hM,hl,ht⟩ := C.approx_limit F hU i
  obtain ⟨A,hA,hshift⟩ := R.shift_bound hB
  obtain ⟨K,hK,h⟩ := C.factor_bound hB
  let t (j : ℕ) := axisTest hB i (R.smooth (hg j).1)
    (fun _ hx ↦ R.push_zero hB (hg j).2.1 hx)
  refine ⟨t,A*M,?_,fun j ↦ (hshift i (z j) _ (hg j).1 (hg j).2.1 (hg j).2.2).trans
    (mul_le_mul_of_nonneg_left (hM j) hA)⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht' := ht.const_mul (Real.sqrt K)
  rw [mul_zero] at ht'
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) ht'
  rw [show ‖valL hB n (t j) - C.part i (U j)‖ = _ from R.error_norm i (U j)
    (hg j).1 (hg j).2.1]
  exact R.push_error hB hK.le h i (U j) (hg j).1 (hl j)

end RobustWave
