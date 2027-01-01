module

public import Solution.PieceNorm

/-! Riemannian-to-coordinate L² comparison for the entire first jet, with the Gram determinant prescribed by Induced. -/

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


def jetSq (B : Body (m+1) X) (u : X → Vec n) (x : X) :=
  ‖u x‖^2 + gradSize B u x ^ 2

def coordSq (i : Fin n) (u : X → Vec n) (y : V) :=
  ‖C.localize i u y‖^2 + ‖fderiv ℝ (C.localize i u) y‖^2

theorem jet_cont (hB : Admissible B) (hu : Test B u) : Continuous (jetSq B u) :=
  (hu.1.continuous.norm.pow 2).add ((hB.gradSize_continuous hu.1).pow 2)

theorem integration {f : X → ℝ} (hB : Admissible B) (hf : Continuous f) :
    IntegrableOn (fun y ↦ areaFactor B C.P.ψ y * f (C.P.ψ y)) (C.Ω : Set V) := by
  have hψ : ContinuousOn C.P.ψ C.K :=
    C.P.ψ.continuousOn.mono (C.P.src.symm ▸ C.loc)
  exact (((C.factor_cont hB).mul (hf.comp_continuousOn hψ)).integrableOn_compact C.compact).mono_set
    C.sub

theorem bound_ratio (hB : Admissible B) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ C.K, 2 * C.weight y ^ 2 ≤ M * areaFactor B C.P.ψ y := by
  have h : ContinuousOn (fun y ↦ 2 * C.weight y ^ 2 / areaFactor B C.P.ψ y) C.K :=
    (continuousOn_const.mul ((C.weight_cont hB).pow _)).div (C.factor_cont hB)
      (fun _ hy ↦ (C.factor_pos hy).ne')
  obtain ⟨M,hM⟩ := C.compact.exists_bound_of_continuousOn h
  refine ⟨|M|+1,by positivity,fun y hy ↦ (div_le_iff₀ (C.factor_pos hy)).mp ?_⟩
  have h' := hM y hy
  rw [Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans (h'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

theorem bound_coordSq (i : Fin n) (hu : Test B u) (hy : y ∈ C.K) :
    C.coordSq i u y ≤ 2 * C.weight y ^ 2 * jetSq B u (C.P.ψ y) := by
  unfold coordSq jetSq
  have h := C.diff_bound i hu hy
  let a := ‖C.localize i u y‖
  let b := ‖fderiv ℝ (C.localize i u) y‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  change a ^ 2 + b ^ 2 ≤ _
  have h₁ : a^2 + b^2 ≤ (a+b)^2 := by nlinarith [mul_nonneg ha hb]
  refine h₁.trans ((pow_le_pow_left₀ (add_nonneg ha hb) h 2).trans ?_)
  rw [mul_pow]
  have h₂ (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  exact (mul_le_mul_of_nonneg_left (h₂ _ _) (sq_nonneg _)).trans_eq (by ring)

variable [T2Space X] [BorelSpace X]

theorem jet_integral (hB : Admissible B) (hu : Test B u) :
    (∫ x, jetSq B u x ∂B.vol) = h1 B u ^ 2 := by
  rw [h1,Real.sq_sqrt (by positivity),l2_sq (hu.memLp hB.volumeFacts),
    l2_sq (hu.memLp_gradSize hB)]
  simp only [Real.norm_eq_abs,sq_abs,jetSq]
  exact integral_add (hB.vol_int (hu.1.continuous.norm.pow 2).continuousOn)
    (hB.vol_int ((hB.gradSize_continuous hu.1).pow 2).continuousOn)

theorem chart_integral (hB : Admissible B) {f : X → ℝ} (hf : Continuous f) :
    ∫ y in (C.Ω : Set V), areaFactor B C.P.ψ y * f (C.P.ψ y) =
      ∫ x in C.P.ψ '' (C.Ω : Set V), f x ∂B.vol :=
  (hB.2.2.2.2.2.2.1.param_integral C.param ((C.factor_cont hB).mono C.sub)
    f hf.continuousOn).symm

theorem bound_integral (hB : Admissible B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} (i : Fin n) {u : X → Vec n}, Test B u →
      (∫ y in (C.Ω : Set V), C.coordSq i u y) ≤ M * h1 B u ^ 2 := by
  obtain ⟨M,hM,h⟩ := C.bound_ratio hB
  refine ⟨M,hM,fun {n} i {u} hu ↦ ?_⟩
  have hf := jet_cont hB hu
  have hp (x : X) : 0 ≤ jetSq B u x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    ((C.integration hB hf).const_mul M) ?_).trans ?_
  swap
  · rw [integral_const_mul,C.chart_integral hB hf,← jet_integral hB hu]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hB.vol_int hf.continuousOn)
      (.of_forall hp)) hM.le
  filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet] with y hy
  exact (C.bound_coordSq i hu (C.sub hy)).trans
    ((mul_le_mul_of_nonneg_right (h _ (C.sub hy)) (hp _)).trans_eq (mul_assoc _ _ _))

end Piece

end RobustWave
