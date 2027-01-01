module

public import Solution.FullSupport
public import Solution.ClassicalLift

/-! Core homogeneity, identification of the square integrals, and separation by the frozen dual norm. -/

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

section
variable {A H : Type*} [MeasurableSpace A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure A} {q : A → H}

theorem l2_sq (hq : MemLp q 2 μ) :
    l2 μ q ^ 2 = ∫ x, ‖q x‖ ^ 2 ∂μ := by
  rw [l2_eq_norm hq,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq.coeFn_toLp] with x hx
  simp only [hx,real_inner_self_eq_norm_sq]

theorem l2_smul (hq : MemLp q 2 μ) (r : ℝ) :
    l2 μ (r • q) = |r| * l2 μ q := by
  rw [l2_eq_norm (hq.const_smul r),MemLp.toLp_const_smul,l2_eq_norm hq,norm_smul,Real.norm_eq_abs]
end

variable [IsManifold (Iₑ d) ∞ X]

variable {U V W : X → Vec n}

omit [IsManifold (Iₑ d) ∞ X] in
theorem Test.smul (hu : Test B U) (r : ℝ) : Test B (r • U) :=
  ⟨(r • ContinuousLinearMap.id ℝ (Vec n)).contDiff.contMDiff.comp hu.1,fun x hx ↦ by rw [Pi.smul_apply,hu.2 x hx,smul_zero]⟩

theorem Test.grad_smul (hu : Test B U) (r : ℝ) :
    gradSize B (r • U) = |r| • gradSize B U := by
  ext x
  let c := chartAt (Vec d) x
  have hd := (field_reg_at (mem_chart_source (Vec d) x) (hu.1 x)).differentiableAt (by simp)
  have he : fderiv ℝ ((r • U) ∘ c.symm) (c x) = r • fderiv ℝ (U ∘ c.symm) (c x) :=
    (hd.hasFDerivAt.const_smul r).fderiv
  unfold c at he
  have hh : gradPair B (r • U) (r • U) x = r ^ 2 * gradPair B U U x := by
    simp only [gradPair,gradPairAt,metricTrace,he,smul_apply,smul_eq_mul,real_inner_smul_left,
      real_inner_smul_right,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  change Real.sqrt (gradPair B (r • U) (r • U) x) = |r| * Real.sqrt (gradPair B U U x)
  rw [hh,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

variable [T2Space X] [BorelSpace X]
theorem Test.h1_smul (hu : Test B U) (hB : Admissible B) (r : ℝ) :
    h1 B (r • U) = |r| * h1 B U := by
  rw [h1,hu.grad_smul,l2_smul (hu.memLp hB.volumeFacts),l2_smul (hu.memLp_gradSize hB),abs_abs,
    mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _),h1]

theorem DualData.apply_le {v : (X → Vec n) → ℝ} (hv : DualData B v) (hB : Admissible B)
    (hu : Test B U) : |v U| ≤ minusOne B v * h1 B U := by
  have hz : v 0 = 0 := by
    have h : Test B (0 : X → Vec n) := by simpa using hu.smul 0
    simpa using (hv.1 U 0 hu h 1).symm
  have hh := (l2_nonneg B.vol U).trans (h1_dom_l2 B U)
  rcases hh.eq_or_lt with he|hp
  · obtain ⟨C,_,hc⟩ := hv.2
    simpa only [← he,mul_zero] using hc U hu
  have h := hu.smul (h1 B U)⁻¹
  have h' : h1 B ((h1 B U)⁻¹ • U) ≤ 1 := by
    rw [hu.h1_smul hB,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have h0 : Test B (0 : X → Vec n) := by simpa using hu.smul 0
  have hh' := hv.1 U 0 hu h0 (h1 B U)⁻¹
  rw [hz,add_zero,add_zero] at hh'
  have hk := hv.bound h h'
  rw [hh',abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at hk
  exact hk.trans_eq (mul_comm _ _)

theorem pair_minusOne_zero {p : ℝ × X → Vec n} {t : ℝ} (hB : Admissible B)
    (hp : Test B (fun x ↦ p (t,x))) (hz : minusOne B (pair B p t) = 0) :
    l2 B.vol (fun x ↦ p (t,x)) = 0 := by
  have hm := hp.memLp hB.volumeFacts
  have hh := (pair_dualData hB.volumeFacts hm).apply_le hB hp
  rw [hz,zero_mul,pair_rep hm.coeFn_toLp.symm hm,real_inner_self_eq_norm_sq,← l2_eq_norm hm,
    abs_of_nonneg (sq_nonneg _)] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

end RobustWave
