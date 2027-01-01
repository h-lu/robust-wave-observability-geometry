module

public import Solution.EnergySpace

/-! Graph approximation by smooth Dirichlet tests. Boundedness of the shifted Laplacians suffices for the annihilator argument, so no strong convergence of their second derivatives is postulated. -/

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

variable {hB : Admissible B} {u v w : X → Vec n}

open Core
local notation "L" => Lp (Vec n) 2 B.vol

theorem Core.value_ext {f g : L} (h : ∀ u : Core hB n, ⟪valL hB n u,f⟫ = ⟪valL hB n u,g⟫) :
    f = g := by
  refine ext_inner_left ℝ fun w ↦ (dense_valL hB n).induction_on
    (p := fun z ↦ ⟪z,f⟫ = ⟪z,g⟫) w ?_ h
  exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)

def Core.shift (hB : Admissible B) (n : ℕ) : Core hB n →ₗ[ℝ] Lp (Vec n) 2 B.vol where
  toFun := Core.shifted
  map_add' u v := by
    apply Core.value_ext (hB := hB)
    intro w
    rw [← inner_def,inner_add_right,inner_add_right,← inner_def,← inner_def]
  map_smul' r u := by
    apply Core.value_ext (hB := hB)
    intro w
    rw [RingHom.id_apply,← inner_def,real_inner_smul_right,real_inner_smul_right,← inner_def]

theorem Core.shift_symmetric (u v : Core hB n) :
    ⟪shift hB n u,valL hB n v⟫ = ⟪valL hB n u,shift hB n v⟫ := by
  change ⟪u.shifted,valL hB n v⟫ = ⟪valL hB n u,v.shifted⟫
  rw [real_inner_comm,← inner_def,← inner_def,real_inner_comm]

theorem Core.shift_inner (u v : Core hB n) :
    ⟪valL hB n u,shift hB n v⟫ = ⟪u,v⟫ := rfl

theorem Core.norm_le_shift (u : Core hB n) : ‖u‖ ≤ ‖shift hB n u‖ := by
  rcases (norm_nonneg u).eq_or_lt with h|h
  · rw [← h]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h
  rw [← sq,← real_inner_self_eq_norm_sq,← shift_inner]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right u.valL_le (norm_nonneg _))

def GraphBound (hB : Admissible B) (z : L) : Prop :=
  ∃ (u : ℕ → Core hB n) (M : ℝ),
    Tendsto (fun j ↦ valL hB n (u j)) atTop (𝓝 z) ∧ ∀ j, ‖shift hB n (u j)‖ ≤ M

namespace GraphBound

theorem zero (hB : Admissible B) (n : ℕ) : GraphBound hB (0 : Lp (Vec n) 2 B.vol) := by
  exact ⟨fun _ ↦ 0,0,by simp,
    fun j ↦ by simp⟩

theorem add {u v : L} (hu : GraphBound hB u) (hv : GraphBound hB v) :
    GraphBound hB (u+v) := by
  obtain ⟨U,M,hU,hM⟩ := hu
  obtain ⟨V,N,hV,hN⟩ := hv
  refine ⟨fun j ↦ U j + V j,M+N,?_,fun j ↦ ?_⟩
  · simp only [map_add]; exact hU.add hV
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hM j) (hN j))

theorem sum {ι : Type*} [Fintype ι] (u : ι → L) (hu : ∀ i, GraphBound hB (u i)) :
    GraphBound hB (∑ i, u i) :=
  Finset.sum_induction u (GraphBound hB) (fun _ _ ↦ add) (zero hB n) (fun i _ ↦ hu i)

theorem orthogonal {z f g : L} (hz : GraphBound hB z)
    (hf : ∀ u : Core hB n, ⟪z,shift hB n u⟫ = ⟪f,valL hB n u⟫)
    (hg : ∀ u : Core hB n, ⟪shift hB n u,g⟫ = 0) : ⟪f,g⟫ = 0 := by
  obtain ⟨U,M,hU,hM⟩ := hz
  have hh' (y : L) : |⟪f,y⟫| ≤ M * ‖y-g‖ := by
    refine (dense_valL hB n).induction_on (p := fun y ↦ |⟪f,y⟫| ≤ M * ‖y-g‖)
      y (isClosed_le (continuous_const.inner continuous_id).abs
        (continuous_const.mul (continuous_id.sub continuous_const).norm)) fun u ↦ ?_
    rw [← hf]
    refine le_of_tendsto (hU.inner (tendsto_const_nhds (x := shift hB n u))).abs
      (.of_forall fun j ↦ ?_)
    rw [← shift_symmetric,← sub_zero ⟪_,_⟫,← hg (U j),← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  simpa using hh' g

end GraphBound

end RobustWave
