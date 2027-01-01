module

public import Solution.PieceIntegral
public import Solution.CompactTransfer

/-! Reassembly in the original volume. The discrepancy in one localized component is controlled by the coordinate L² distance, including near the boundary. -/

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

namespace Piece
variable (C : Piece B)

omit [IsManifold Iₘ ∞ X] in
theorem norm_unit_axis (i : Fin n) : ‖axis i‖ = 1 := by simp [axis]

def chunk (i : Fin n) (u : X → Vec n) (x : X) : Vec n :=
  (C.χ x * u x i) • axis i

omit [IsManifold Iₘ ∞ X] in
theorem chunk_sum (u : X → Vec n) (x : X) : ∑ i, C.chunk i u x = C.χ x • u x := by
  simp only [chunk,mul_smul,← Finset.smul_sum,sum_axis]

omit [IsManifold Iₘ ∞ X] in
theorem chunk_cont (i : Fin n) (hu : Test B u) : Continuous (C.chunk i u) :=
  (C.reg.continuous.mul
    ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.comp hu.1.continuous)).smul continuous_const

theorem factor_bound (hB : Admissible B) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ C.K, areaFactor B C.P.ψ y ≤ M := by
  obtain ⟨M,h⟩ := C.compact.exists_bound_of_continuousOn (C.factor_cont hB)
  refine ⟨|M|+1,by positivity,fun y hy ↦ ?_⟩
  have h' := h _ hy
  rw [Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans (h'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

variable [T2Space X] [BorelSpace X] {hB : Admissible B}

def part (i : Fin n) (u : Core hB n) : Lp (Vec n) 2 B.vol :=
  (hB.volumeFacts.memLp (C.chunk_cont i u.test).continuousOn 2).toLp _

omit [IsManifold Iₘ ∞ X] in
theorem part_ae (i : Fin n) (u : Core hB n) : C.part i u =ᵐ[B.vol] C.chunk i u.rep :=
  (hB.volumeFacts.memLp (C.chunk_cont i u.test).continuousOn 2).coeFn_toLp

theorem part_integral (i : Fin n) (u v : Core hB n) :
    dist (C.part i u) (C.part i v)^2 =
      ∫ y in (C.Ω : Set V), areaFactor B C.P.ψ y *
        ‖C.localize i u.rep y - C.localize i v.rep y‖^2 := by
  let F := fun x ↦ ‖C.chunk i u.rep x - C.chunk i v.rep x‖^2
  have hf : Continuous F :=
    ((C.chunk_cont i u.test).sub (C.chunk_cont i v.test)).norm.pow 2
  have he : dist (C.part i u) (C.part i v)^2 = ∫ x, F x ∂B.vol := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (C.part i u) (C.part i v),C.part_ae i u,C.part_ae i v]
      with x h hu hv
    rw [h,Pi.sub_apply,hu,hv,real_inner_self_eq_norm_sq]
  have hz : ∀ᵐ x ∂B.vol, x ∉ C.P.ψ '' (C.Ω : Set V) → F x = 0 := by
    filter_upwards [hB.volumeFacts.supported] with x hx h
    have hχ : C.χ x = 0 := by_contra fun h' ↦ h (C.visible hx h')
    simp [F,chunk,hχ]
  rw [he,← setIntegral_eq_integral_of_ae_compl_eq_zero hz,← C.chart_integral hB hf]
  apply integral_congr_ae
  filter_upwards with y
  simp only [F,chunk,← sub_smul,norm_smul,norm_unit_axis,mul_one,localize]

theorem part_le (hB : Admissible B) (i : Fin n)
    {g : Core hB n → Lp ℝ 2 (volume.restrict (C.Ω : Set V))}
    (hg : ∀ u, g u =ᵐ[volume.restrict C.Ω] C.localize i u.rep) :
    ∃ D : ℝ, 0 < D ∧ ∀ u v, dist (C.part i u) (C.part i v) ≤ D * dist (g u) (g v) := by
  obtain ⟨M,hM,h⟩ := C.factor_bound hB
  refine ⟨Real.sqrt M,by positivity,fun u v ↦ le_of_sq_le_sq ?_ (by positivity)⟩
  rw [C.part_integral,mul_pow,Real.sq_sqrt hM.le,dist_eq_norm,
    ← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  apply integral_mono_of_nonneg
  · filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet] with y hy
    exact mul_nonneg (C.factor_pos (C.sub hy)).le (sq_nonneg _)
  · exact (L2.integrable_inner _ _).const_mul _
  filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet,Lp.coeFn_sub (g u) (g v),
    hg u,hg v] with y hy he hu hv
  rw [real_inner_self_eq_norm_sq,he,Pi.sub_apply,hu,hv]
  exact mul_le_mul_of_nonneg_right (h _ (C.sub hy)) (sq_nonneg _)

end Piece

end RobustWave
