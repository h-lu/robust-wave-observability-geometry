module

public import Solution.Statement

/-! The standard metric in the closed-domain presentation. Sections 1, 12–14. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {Ω : Set (Vec d)}

/-- In the preferred Euclidean chart the metric is the identity at every point. -/
@[simp] theorem flat_metric (Ω : Set (Vec d)) (x y : Vec d) :
    metric (flat Ω) x y = 1 := by
  ext i j
  change ⟪mfderiv (𝓘(ℝ, Vec d)) (𝓘(ℝ, Vec d)) id y
    ((NormedSpace.fromTangentSpace y).symm (axis i)),
    mfderiv (𝓘(ℝ, Vec d)) (𝓘(ℝ, Vec d)) id y
    ((NormedSpace.fromTangentSpace y).symm (axis j))⟫ = _
  rw [mfderiv_id]
  change ⟪axis i, axis j⟫ = _
  simp [axis, EuclideanSpace.inner_single_left, Matrix.one_apply]

@[simp] theorem flat_gamma (Ω : Set (Vec d)) (p y v w : Vec d) :
    gamma (flat Ω) p y v w = 0 := by
  simp [gamma]

@[simp] theorem flat_hess {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Vec d)) (x : Vec d) (h : ℝ × Vec d → F) (z v w : ℝ × Vec d) :
    hess (flat Ω) x h z v w = fderiv ℝ (fun a ↦ fderiv ℝ h a w) z v := by
  simp [hess, show ((0 : ℝ), (0 : Vec d)) = 0 from rfl]

theorem flat_speed (Ω : Set (Vec d)) (x y v : Vec d) :
    (∑ i, ∑ j, metric (flat Ω) x y i j * v i * v j) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Matrix.one_apply, ite_mul, ← sq]

theorem flat_lap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Vec d)) (u : Vec d → F) (x : Vec d) :
    lap (flat Ω) u x =
      ∑ i : Fin d, fderiv ℝ (fun a : ℝ × Vec d ↦
        fderiv ℝ (fun z : ℝ × Vec d ↦ u z.2) a (0, axis i)) (0,x) (0,axis i) := by
  simp [lap, Matrix.one_apply, ite_smul]

theorem flat_gradSize {n : ℕ} (Ω : Set (Vec d)) (u : Vec d → Vec n) (x : Vec d) :
    gradSize (flat Ω) u x = Real.sqrt (∑ i : Fin d, ‖fderiv ℝ u x (axis i)‖ ^ 2) := by
  simp [gradSize, Matrix.one_apply, ite_mul]

theorem flat_smooth {b : ℝ} {f : ℝ × Vec d → ℝ} :
    Smooth (flat Ω) b f ↔ ∃ U, IsOpen U ∧ J b ×ˢ closure Ω ⊆ U ∧ ContDiffOn ℝ ∞ f U := by
  simp +instances [Smooth, flat, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    contMDiffOn_iff_contDiffOn]

end RobustWave
