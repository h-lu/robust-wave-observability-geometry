module

public import Solution.PulledForm

/-! L² control of transported tests, with the actual restrictions of volume on both sides. The plateau equals one wherever the original localized value can be nonzero. -/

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

namespace Plateau
variable (R : Plateau C)

omit [T2Space X] [BorelSpace X] [IsManifold Iₘ ∞ X] in
theorem push_visible (h : x ∈ interior B.D) (hx : R.push f x ≠ 0) :
    x ∈ C.P.ψ '' (C.Ω : Set V) := by
  obtain ⟨y,hy,rfl⟩ := R.support_subset f hx
  exact ⟨y,⟨hy,(C.P.inner_iff (C.loc (interior_subset hy))).mp h⟩,rfl⟩

omit [T2Space X] [BorelSpace X] [IsManifold Iₘ ∞ X] in
theorem push_localize (i : Fin n) (u : X → Vec n) :
    R.push (C.localize i u) = C.χ * compReal i u := by
  ext x
  by_cases ht : x ∈ C.P.ψ.target
  · rw [(R.inside ht _).eq_of_nhds,Function.comp_apply,Pi.mul_apply,Piece.localize,
      C.P.ψ.right_inv ht]
    by_cases hχ : C.χ x = 0
    · simp [hχ]
    rw [Filter.Eventually.self_of_nhds (R.one x (subset_tsupport C.χ hχ)),one_mul]
    rfl
  have hχ : C.χ x = 0 := by_contra fun h ↦ ht (C.supp (subset_tsupport C.χ h))
  simp [R.zero_out ht,hχ]

omit [T2Space X] [BorelSpace X] [IsManifold Iₘ ∞ X] in
theorem push_sub (f g : V → ℝ) :
    R.push (f - g) = R.push f - R.push g := by
  ext x
  by_cases ht : x ∈ C.P.ψ.target
  · simp [push,ht,mul_sub]
  simp [R.zero_out ht]

theorem push_norm (hB : Admissible B) {M : ℝ}
    (hM : ∀ y ∈ C.K, areaFactor B C.P.ψ y ≤ M)
    (hc : Continuous (R.push f)) (hl : MemLp f 2 (volume.restrict C.Ω)) :
    l2 B.vol (R.push f) ^ 2 ≤ M * l2 (volume.restrict C.Ω) f ^ 2 := by
  have hh : Continuous (fun x ↦ ‖R.push f x‖ ^ 2) := hc.norm.pow 2
  have hz (x : X) (hx : x ∈ interior B.D) (h : x ∉ C.P.ψ '' (C.Ω : Set V)) :
      ‖R.push f x‖^2 = 0 := by
    have h₀ : R.push f x = 0 := by_contra fun h' ↦ h (R.push_visible hx h')
    simp [h₀]
  rw [l2_sq (hB.volumeFacts.memLp hc.continuousOn _),C.restrict_integral hB hh hz,l2_sq hl,
    ← integral_const_mul]
  apply integral_mono_of_nonneg _ (hl.norm.integrable_sq.const_mul _)
  · filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet] with y hy
    rw [R.on_patch (C.loc (C.sub hy)),norm_mul,mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := R.bound y
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_right (C.factor_pos (C.sub hy)).le
      (pow_le_one₀ h.1 h.2)).trans (hM _ (C.sub hy))
  · filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet] with y hy
    exact mul_nonneg (C.factor_pos (C.sub hy)).le (sq_nonneg _)

theorem push_test_bound (hB : Admissible B) :
    ∃ D : ℝ, 0 < D ∧ ∀ φ : 𝓓(upper m, ℝ),
      l2 B.vol (R.push φ) ≤ D * ‖testFunctionLp (mu := volume) 2 φ‖ := by
  obtain ⟨M,hM,h⟩ := C.factor_bound hB
  refine ⟨Real.sqrt M,by positivity,fun φ ↦ ?_⟩
  have he := testFunctionLp_apply_ae (mu := volume) 2 φ
  have hv := (Lp.memLp _).ae_eq he
  have hs := SetLike.coe_subset_coe.mpr C.le_upper
  have hφ := hv.mono_measure (Measure.restrict_mono hs le_rfl)
  refine le_trans (b := Real.sqrt M * l2 (volume.restrict C.Ω) φ) ?_ ?_
  · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _ _))
    rw [mul_pow,Real.sq_sqrt hM.le]
    exact R.push_norm hB h (R.smooth φ.contDiff).continuous hφ
  · exact mul_le_mul_of_nonneg_left ((l2_mono (Measure.restrict_mono hs le_rfl) hv).trans_eq
      (l2_norm_of_rep (p := testFunctionLp 2 φ) (EventuallyEq.symm he)))
      (Real.sqrt_nonneg _)

omit [T2Space X] [BorelSpace X] [IsManifold Iₘ ∞ X] in
theorem push_test_zero (hB : Admissible B) (φ : 𝓓(upper m, ℝ))
    (hx : x ∈ frontier B.D) : R.push φ x = 0 :=
  R.push_zero hB (fun y hy ↦ by
    by_contra h
    have h' : 0 < y 0 := φ.tsupport_subset (subset_tsupport _ h)
    exact h'.ne' hy) hx

end Plateau

end RobustWave
