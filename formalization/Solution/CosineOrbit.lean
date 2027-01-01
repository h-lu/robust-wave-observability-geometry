module

public import Solution.Modes

/-! Strongly continuous even cosine orbit for the shifted Dirichlet operator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
  [MeasurableSpace X] {B : Body d X} [IsManifold 𝓘(ℝ,Vec d) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)


def orbit (F : L₂) (s : ℝ) : L₂ :=
  D.b.repr.symm ⟨fun i ↦ cos (D.freq i * s) * D.b.repr F i,
    (lp.memℓp (D.b.repr F)).mono' fun i ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)⟩

theorem orbit_coeff (F : L₂) (s : ℝ) (i : D.idx) :
    ⟪D.b i, D.orbit F s⟫ = cos (D.freq i * s) * ⟪D.b i,F⟫ := by
  rw [← D.b.repr_apply_apply,orbit,D.b.repr.apply_symm_apply,← D.b.repr_apply_apply]

@[simp] theorem orbit_zero (F : L₂) : D.orbit F 0 = F := by
  apply hilbert_inner_ext D.b
  intro i
  simp [orbit_coeff]

theorem orbit_even (F : L₂) (s : ℝ) : D.orbit F (-s) = D.orbit F s := by
  apply hilbert_inner_ext D.b
  intro i
  simp [orbit_coeff]

theorem orbit_continuous (F : L₂) : Continuous (D.orbit F) := by
  rw [continuous_iff_continuousAt]
  intro t
  let f (i : D.idx) (s : ℝ) := ((cos (D.freq i * s) - cos (D.freq i * t)) * ⟪D.b i,F⟫)^2
  have h : Continuous fun s ↦ ∑' i, f i s := by
    refine continuous_tsum (fun _ ↦ by unfold f; fun_prop)
      ((D.b.hasSum_inner_mul_inner F F).summable.mul_left 4) ?_
    intro i s
    dsimp [f]
    rw [abs_of_nonneg (sq_nonneg _), real_inner_comm (D.b i) F,
      ← sq,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [sq_le_sq' (show (-2:ℝ) ≤ cos (D.freq i * s) - cos (D.freq i * t) by
      linarith [neg_one_le_cos (D.freq i * s),cos_le_one (D.freq i * t)])
      (show cos (D.freq i * s) - cos (D.freq i * t) ≤ (2:ℝ) by
        linarith [cos_le_one (D.freq i * s),neg_one_le_cos (D.freq i * t)])]
  have hid (s : ℝ) : √(∑' i, f i s) = ‖D.orbit F s - D.orbit F t‖ := by
    let x := D.orbit F s - D.orbit F t
    have he : (∑' i, f i s) = ⟪x,x⟫ := by
      rw [← (D.b.hasSum_inner_mul_inner x x).tsum_eq]
      refine tsum_congr fun i ↦ ?_
      rw [real_inner_comm (D.b i) x]
      simp only [f,x,inner_sub_right,orbit_coeff]
      ring
    rw [he,real_inner_self_eq_norm_sq,sqrt_sq (norm_nonneg _)]
  have hh := h.sqrt.tendsto t
  simp only [hid,sub_self,norm_zero] at hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hh

end Modes

end RobustWave
