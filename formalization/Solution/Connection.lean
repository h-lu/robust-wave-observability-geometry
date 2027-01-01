module

public import Solution.MetricDerivative

/-! The connection term for Euclidean realizations, computed with the frozen indices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ}

theorem ext_axes {x y : Vec d} {L : Vec d →L[ℝ] Vec d} (hs : Function.Surjective L)
    (he : ∀ i, ⟪x, L (axis i)⟫ = ⟪y, L (axis i)⟫) : x = y := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨u,rfl⟩ := hs v
  rw [← sum_axis u]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,he]

theorem gram_reconstruct {G : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G.det)
    {L : Vec d →L[ℝ] Vec d} (hs : Function.Surjective L)
    (he : ∀ i j, G i j = ⟪L (axis i), L (axis j)⟫) (x : Vec d) :
    ∑ k, ∑ l, (G⁻¹ k l * ⟪x,L (axis l)⟫) • L (axis k) = x := by
  apply ext_axes hs
  intro j
  simp only [sum_inner,real_inner_smul_left]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (G * G⁻¹) j l * ⟪x,L (axis l)⟫ := by
      simp only [Matrix.mul_apply,Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [he j k,real_inner_comm (L (axis k)) (L (axis j))]
      ring
    _ = _ := by simp [Matrix.mul_nonsing_inv G hG,Matrix.one_apply]

theorem bilinear_axes (N : Vec d →L[ℝ] Vec d →L[ℝ] Vec d) (u v : Vec d) :
    N u v = ∑ i, ∑ j, (u i * v j) • N (axis i) (axis j) := by
  conv_lhs => rw [← sum_axis u,← sum_axis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  exact smul_comm _ _ _
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable [IsManifold (Iₑ d) ∞ X] {Φ : X → Vec d} {y : Vec d}

theorem Realizes.lower_gamma (hΦ : Realizes B Φ) (hB : Admissible B)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    (i j l : Fin d) :
    let N := fderiv ℝ (fderiv ℝ (chartMap p Φ)) y
    let L := fderiv ℝ (chartMap p Φ) y
    let dg := fun a b c ↦ fderiv ℝ (fun w ↦ metric B p w b c) y (axis a)
    dg i j l + dg j i l - dg l i j = 2 * ⟪N (axis i) (axis j),L (axis l)⟫ := by
  let φ := chartMap p Φ
  let N := fderiv ℝ (fderiv ℝ φ) y
  let L := fderiv ℝ φ y
  have hsym (u v : Vec d) : N u v = N v u :=
    ((hΦ.regular hy).isSymmSndFDerivAt (by simp)).eq u v
  dsimp only
  rw [hΦ.dg hB hy hx,hΦ.dg hB hy hx,hΦ.dg hB hy hx]
  rw [hsym (axis j) (axis i),hsym (axis l) (axis j),hsym (axis l) (axis i),
    real_inner_comm (L (axis j)) (N (axis i) (axis l))]
  ring

theorem Realizes.gamma_image (hΦ : Realizes B Φ) (hB : Admissible B)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    (u v : Vec d) :
    let φ := chartMap p Φ
    fderiv ℝ φ y (gamma B p y u v) = fderiv ℝ (fderiv ℝ φ) y u v := by
  let L := fderiv ℝ (chartMap p Φ) y
  let N := fderiv ℝ (fderiv ℝ (chartMap p Φ)) y
  have hrec := gram_reconstruct (isUnit_iff_ne_zero.mpr (metric_pos B hy).det_pos.ne')
    (hΦ.bijective hy hx).2 (hΦ.entry hy hx)
  change L _ = N u v
  rw [bilinear_axes]
  simp only [gamma,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← hrec (N (axis i) (axis j))]
  simp only [Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hΦ.lower_gamma hB hy hx i j l]
  dsimp only [L,N]
  congr 1
  ring

end RobustWave
