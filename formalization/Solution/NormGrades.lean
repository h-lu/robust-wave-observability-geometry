module

public import Solution.ColumnControl

/-! From fixed directions to operator norms in the spacetime chart. The same argument preserves rapid decay. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}

variable {e : ℤ} {c : Bool} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem vec_bound (x : Vec d) : ‖x‖ ≤ ∑ j, ‖x j‖ := by
  calc
    ‖x‖ = ‖∑ j, x j • axis j‖ := by rw [sum_axis]
    _ ≤ ∑ j, ‖x j • axis j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul,axis]

theorem flat_decomp (x : Flat d) : x = x.1 • (1,0) + ∑ j, x.2 j • (0,axis j) := by
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,sum_axis]

theorem op_bound [NormedSpace ℝ E] (A : Flat d →L[ℝ] E) :
    ‖A‖ ≤ ‖A (1,0)‖ + ∑ j, ‖A (0,axis j)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have he := congrArg A (flat_decomp v)
  rw [map_add,map_smul,map_sum] at he
  rw [he,add_mul,Finset.sum_mul]
  apply (norm_add_le ..).trans
  refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  · rw [norm_smul,mul_comm]; gcongr; exact norm_fst_le v
  · rw [map_smul,norm_smul,mul_comm]; gcongr
    exact (PiLp.norm_apply_le v.2 j).trans (norm_snd_le v)

theorem norm_real {f : ι → ℝ} (h : Grade W e c f) :
    Grade W e c (fun i ↦ ‖f i‖) := grade_mono h (by simp)

theorem norm_pair {f : ι → E × F} (h₁ : Grade W e c (fun i ↦ ‖(f i).1‖))
    (h₂ : Grade W e c (fun i ↦ ‖(f i).2‖)) : Grade W e c (fun i ↦ ‖f i‖) := by
  apply grade_mono (h₁.add h₂)
  filter_upwards with i
  rw [abs_of_nonneg (norm_nonneg _),Prod.norm_def,Pi.add_apply]
  apply le_trans _ (le_abs_self _)
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem norm_vec {f : ι → Vec d} (h : ∀ j, Grade W e c (fun i ↦ f i j)) :
    Grade W e c (fun i ↦ ‖f i‖) := by
  apply grade_mono (Grade.sum (s:=Finset.univ) (fun j _ ↦ norm_real (h j)))
  filter_upwards with i
  rw [abs_of_nonneg (norm_nonneg _),Finset.sum_apply]
  exact (vec_bound _).trans (le_abs_self _)

theorem norm_flat {f : ι → Flat d} (ht : Grade W e c (fun i ↦ (f i).1))
    (hs : ∀ j, Grade W e c (fun i ↦ (f i).2 j)) : Grade W e c (fun i ↦ ‖f i‖) :=
  norm_pair (norm_real ht) (norm_vec hs)

theorem norm_op [NormedSpace ℝ E] {A : ι → Flat d →L[ℝ] E}
    (h : ∀ v, Grade W e c (fun i ↦ ‖A i v‖)) : Grade W e c (fun i ↦ ‖A i‖) := by
  apply grade_mono ((h (1,0)).add (Grade.sum (s:=Finset.univ) (fun j _ ↦ h (0,axis j))))
  filter_upwards with i
  rw [abs_of_nonneg (norm_nonneg _),Pi.add_apply,Finset.sum_apply]
  exact (op_bound _).trans (le_abs_self _)

end Packet

end RobustWave
