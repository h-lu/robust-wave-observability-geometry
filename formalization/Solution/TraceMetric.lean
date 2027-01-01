module

public import Solution.Transport

/-! The inverse metric in overlapping charts and the corresponding contraction of two covariant indices. -/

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

open scoped Matrix

def metricTrace (B : Body d X) (p : X) (y : Vec d) (A : Vec d → Vec d → E) :=
  ∑ i, ∑ j, (metric B p y)⁻¹ i j • A (axis i) (axis j)

theorem sharp_entry (B : Body d X) (p : X) (y : Vec d) (i j : Fin d) :
    (sharp B p y (EuclideanSpace.proj j)) i = (metric B p y)⁻¹ i j := by
  simp [sharp,axis,Pi.single_apply,mul_ite]

theorem metric_inv_symm (B : Body d X) (p : X) (y : Vec d) (i j : Fin d) :
    (metric B p y)⁻¹ i j = (metric B p y)⁻¹ j i := by
  have h : (metric B p y)ᵀ = metric B p y := by
    ext i j
    rw [Matrix.transpose_apply,← gForm_axes,← gForm_axes,gForm_symm]
  change _ = ((metric B p y)⁻¹)ᵀ i j
  rw [Matrix.transpose_nonsing_inv,h]

variable [IsManifold (Iₑ d) ∞ X]
theorem sharp_change (B : Body d X) (h : y ∈ (changeChart x p).source) (l : Vec d →L[ℝ] ℝ) :
    let L := fderiv ℝ (changeChart x p) y
    L (sharp B x y (l.comp L)) = sharp B p (changeChart x p y) l := by
  apply gForm_ext B (changeChart_target h)
  intro w
  obtain ⟨v,rfl⟩ := (changeChart_bijective h).2 w
  rw [← form_change B h,sharp_apply B (p := x) h.1,sharp_apply B (changeChart_target h)]
  rfl

theorem inverse_change (B : Body d X) (h : y ∈ (changeChart x p).source) (k l : Fin d) :
    let L := fderiv ℝ (changeChart x p) y
    ∑ i, ∑ j, (metric B x y)⁻¹ i j * ((L (axis i)) k * (L (axis j)) l) =
      (metric B p (changeChart x p y))⁻¹ k l := by
  rw [← sharp_entry,← sharp_change B h]
  simp [sharp]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem trace_change (B : Body d X) (h : y ∈ (changeChart x p).source)
    {A C : Vec d → Vec d → E}
    (he : ∀ u v, A u v = C (fderiv ℝ (changeChart x p) y u) (fderiv ℝ (changeChart x p) y v))
    (hb : ∀ u v : Vec d, C u v = ∑ i, ∑ j, (u i * v j) • C (axis i) (axis j)) :
    metricTrace B x y A = metricTrace B p (changeChart x p y) C := by
  let L := fderiv ℝ (changeChart x p) y
  let T := fun e k : Fin d × Fin d ↦
    ((metric B x y)⁻¹ e.1 e.2 * (L (axis e.1) k.1 * L (axis e.2) k.2)) •
      C (axis k.1) (axis k.2)
  calc
    _ = ∑ e, ∑ k, T e k := by
      simp only [metricTrace,T,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [he,hb]
      simp only [Finset.smul_sum,mul_smul,L]
    _ = ∑ k, ∑ e, T e k := Finset.sum_comm
    _ = _ := by
      simp only [metricTrace,T,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← inverse_change B h]
      simp only [Finset.sum_smul,L]

omit [IsManifold (Iₑ d) ∞ X] in
theorem gamma_axes (B : Body d X) (p : X) (y u v : Vec d) :
    gamma B p y u v = ∑ i, ∑ j, (u i * v j) • gamma B p y (axis i) (axis j) := by
  let c := fun i j k l ↦ (metric B p y)⁻¹ k l *
    (fderiv ℝ (fun a ↦ metric B p a j l) y (axis i) +
      fderiv ℝ (fun a ↦ metric B p a i l) y (axis j) -
      fderiv ℝ (fun a ↦ metric B p a i j) y (axis l)) / 2
  have hc (w z : Vec d) :
      gamma B p y w z = ∑ i, ∑ j, ∑ k, ∑ l, (w i*z j*c i j k l) • axis k := by
    simp only [gamma,c,mul_div_assoc,mul_assoc]
  rw [hc]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hc]
  simp [axis,ite_mul,Finset.smul_sum,mul_smul]

omit [IsManifold (Iₑ d) ∞ X] [MeasurableSpace X] in
theorem form_axes (N : Vec d →L[ℝ] Vec d →L[ℝ] E) (u v : Vec d) :
    N u v = ∑ i, ∑ j, (u i * v j) • N (axis i) (axis j) := by
  conv_lhs => rw [← sum_axis u,← sum_axis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

end RobustWave
