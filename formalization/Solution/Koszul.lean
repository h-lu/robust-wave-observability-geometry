module

public import Solution.MetricForm

/-! Index raising and the coordinate Koszul identity for the exact frozen Christoffel contraction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}

/-- Raise a cotangent vector using the coordinate inverse. -/
def sharp (B : Body d X) (p : X) (y : Vec d) (l : Vec d →L[ℝ] ℝ) : Vec d :=
  ∑ i, ∑ j, ((metric B p y)⁻¹ i j * l (axis j)) • axis i

theorem form_inverse (B : Body d X) (p : X) {y : Vec d}
    (hu : IsUnit (metric B p y).det) (a : Fin d → ℝ) (w : Vec d) :
    gForm B p y (∑ i, ∑ j, ((metric B p y)⁻¹ i j * a j) • axis i) w =
      ∑ j, w j * a j := by
  have he (k : Fin d) :
      gForm B p y (∑ i, ∑ j, ((metric B p y)⁻¹ i j * a j) • axis i) (axis k) = a k := by
    rw [gForm_symm]
    simp only [map_sum,map_smul,smul_eq_mul,gForm_axes]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (metric B p y * (metric B p y)⁻¹) k j * a j := by
        simp only [Matrix.mul_apply,Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
      _ = _ := by simp [Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
  conv_lhs => rw [← sum_axis w]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,he]

variable [IsManifold (Iₑ d) ∞ X]

theorem sharp_apply (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (l : Vec d →L[ℝ] ℝ) (w : Vec d) :
    gForm B p y (sharp B p y l) w = l w := by
  rw [sharp,form_inverse B p (isUnit_iff_ne_zero.mpr (metric_pos B hy).det_pos.ne')]
  conv_rhs => rw [← sum_axis w]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem sharp_nonzero (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    {l : Vec d →L[ℝ] ℝ} (hl : l ≠ 0) : sharp B p y l ≠ 0 := by
  intro he
  apply hl
  apply ContinuousLinearMap.ext
  intro w
  rw [← sharp_apply B hy l w,he,map_zero,zero_apply]

theorem sharp_pos (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    {l : Vec d →L[ℝ] ℝ} (hl : l ≠ 0) : 0 < l (sharp B p y l) := by
  rw [← sharp_apply B hy l (sharp B p y l)]
  exact gForm_pos B hy (sharp_nonzero B hy hl)

set_option synthInstance.maxHeartbeats 120000 in
theorem lower_coeff (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (i j : Fin d) (w : Vec d) (r : ℝ) :
    let dg := fun a b c ↦ fderiv ℝ (fun z ↦ metric B p z b c) y (axis a)
    let D := fderiv ℝ (gForm B p) y
    gForm B p y (∑ k, ∑ l, (r * (metric B p y)⁻¹ k l *
      (dg i j l + dg j i l - dg l i j) / 2) • axis k) w =
      r * (D (axis i) (axis j) w + D (axis j) (axis i) w - D w (axis i) (axis j)) / 2 := by
  let D := fderiv ℝ (gForm B p) y
  let a := fun l ↦ r * (D (axis i) (axis j) (axis l) + D (axis j) (axis i) (axis l) -
    D (axis l) (axis i) (axis j)) / 2
  dsimp only
  simp only [hB.form_entry hy]
  refine Eq.trans ?_ ((form_inverse B p (isUnit_iff_ne_zero.mpr (metric_pos B hy).det_pos.ne')
    a w).trans ?_)
  · congr 2
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    unfold a D
    congr 1
    ring
  · conv_rhs => rw [← sum_axis w]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    unfold a D
    ring

set_option synthInstance.maxHeartbeats 120000 in
theorem Admissible.koszul (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (u v w : Vec d) :
    let D := fderiv ℝ (gForm B p) y
    2 * gForm B p y (gamma B p y u v) w = D u v w + D v u w - D w u v := by
  dsimp only
  unfold gamma
  rw [map_sum,sum_apply,Finset.mul_sum]
  conv_rhs => rw [← sum_axis u]
  conv_rhs =>
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum,sum_apply,Finset.mul_sum]
  conv_rhs => rw [← sum_axis v]
  conv_rhs =>
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lower_coeff hB hy i j w (u i * v j)]
  ring

end RobustWave
