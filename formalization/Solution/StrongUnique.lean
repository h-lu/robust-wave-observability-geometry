module

public import Solution.StrongGrowth

/-! Vanishing of a smooth trajectory with zero weak initial state at any one time. In particular a nonzero smooth invisible trajectory remains a counterexample on shorter intervals. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

theorem Test.grad_norm (hφ : Test B φ) (hB : Admissible B)
    [T2Space X] [BorelSpace X] [SecondCountableTopology X] :
    l2 B.vol (gradSize B φ)^2 = -(∫ x, ⟪φ x,lap B φ x⟫ ∂B.vol) := by
  rw [l2_sq (hφ.memLp_gradSize hB),hφ.green hB hφ.1,neg_neg]
  simp only [Real.norm_eq_abs,sq_abs,gradSize_sq B]

theorem Test.grad_norm_zero (hφ : Test B φ) (hB : Admissible B)
    [T2Space X] [BorelSpace X] [SecondCountableTopology X]
    (hz : l2 B.vol φ = 0) : l2 B.vol (gradSize B φ) = 0 := by
  apply sq_eq_zero_iff.mp
  rw [hφ.grad_norm hB,neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [(l2_eq_zero_iff (hφ.memLp hB.volumeFacts)).mp hz] with x hx
  simp [hx]


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem StrongEquation.unique_from_states (hw : StrongEquation B b A w) (hB : Admissible B)
    (hb : 0 < b) (hs : s ∈ J b)
    (hwz : l2 B.vol (fun x ↦ w (s,x)) = 0) (hpz : l2 B.vol (fun x ↦ dt w (s,x)) = 0) :
    EqOn w 0 (J b ×ˢ B.D) := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := -b) (b := b)).prod hB.2.1).exists_bound_of_continuousOn
    hw.pot.continuousOn
  let μ := Real.sqrt (max 1 C)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hA (z) (hz : z ∈ J b ×ˢ B.D) : ‖A z‖ ≤ μ^2 := by
    rw [show μ^2 = max 1 C from Real.sq_sqrt (by positivity)]
    exact (hC z hz).trans (le_max_right _ _)
  have he : smoothEnergy B μ w s = 0 := by
    have hg := (hw.test hs).grad_norm_zero hB hwz
    rw [hB.energy_eq μ hw.reg s,hwz,hpz,show l2 B.vol (fun x ↦ gradLength B w (s,x)) = 0 from hg]
    ring
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have hh := hw.growth hB hb hμ.le hA hs ht
  rw [he,zero_mul,hB.energy_eq μ hw.reg] at hh
  have hle : μ^2 * l2 B.vol (fun x ↦ w (t,x))^2 ≤ 0 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hh)
  have hz : l2 B.vol (fun x ↦ w (t,x)) = 0 := by
    apply sq_eq_zero_iff.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (sq_pos_of_pos hμ)) (sq_nonneg _)
  exact hB.eqOn_of_l2_zero (space_reg hw.reg t).continuous ((hw.test ht).memLp hB.volumeFacts)
    hz hx

theorem StrongEquation.unique_weak (hw : StrongEquation B b A w) (hB : Admissible B)
    (hb : 0 < b) (hs : s ∈ J b) (hz : xNorm B w (pair B (dt w)) s ≤ 0) :
    EqOn w 0 (J b ×ˢ B.D) := by
  rw [xNorm] at hz
  have hz := Real.sqrt_eq_zero'.mp (le_antisymm hz (Real.sqrt_nonneg _))
  apply hw.unique_from_states hB hb hs
  · exact sq_eq_zero_iff.mp (le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans hz) (sq_nonneg _))
  · apply pair_minusOne_zero (p := dt w) (t := s) hB (dt_test hw.reg hw.boundary hb hs)
    exact sq_eq_zero_iff.mp (le_antisymm ((le_add_of_nonneg_left (sq_nonneg _)).trans hz) (sq_nonneg _))

theorem StrongEquation.unique_energy (hw : StrongEquation B b A w) (hB : Admissible B)
    (hb : 0 < b) (hs : s ∈ J b) (hz : eNorm B w (dt w) (gradLength B w) s ≤ 0) :
    EqOn w 0 (J b ×ˢ B.D) :=
  hw.unique_weak hB hb hs (((hw.energy hB).xNorm_le_eNorm hB.volumeFacts hs).trans hz)

end RobustWave
