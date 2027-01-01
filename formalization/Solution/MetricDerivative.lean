module

public import Solution.Isometric
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Recover metric derivatives from the interior, including points on a weakly convex wall. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Euclidean
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {x : Y} {f g : Y → Z}

theorem c1_germ_limit (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g) :
    fderiv ℝ f x = fderiv ℝ g x := by
  apply tendsto_nhds_unique_of_frequently_eq
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
    (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact he.mono fun _ h ↦ h.fderiv_eq

theorem c2_direction (hf : ContDiffAt ℝ 2 f x) (v : Y) :
    HasFDerivAt (fun y ↦ fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  simpa using h.clm_apply (hasFDerivAt_const v x)

theorem c2_second (hf : ContDiffAt ℝ 2 f x) (u v : Y) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
  rw [(c2_direction hf v).fderiv]
  rfl
end Euclidean
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable [IsManifold (Iₑ d) ∞ X] {Φ : X → Vec d} {y : Vec d}

omit [IsManifold (Iₑ d) ∞ X] in
/-- Agreement on the closed domain determines the first derivatives in the
chart. Only interior germs are used before taking the limit. -/
theorem Admissible.chart_germ (hB : Admissible B)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    {f g : Vec d → ℝ}
    (he : ∀ z ∈ (chartAt (Vec d) p).target, (chartAt (Vec d) p).symm z ∈ B.D → f z = g z) :
    ∃ᶠ z in 𝓝 y, f =ᶠ[𝓝 z] g := by
  let c := chartAt (Vec d) p
  have ha : y ∈ c.symm.source ∩ c.symm ⁻¹' closure (interior B.D) :=
    ⟨hy, by rw [hB.2.2.2.1]; exact hx⟩
  rw [c.symm.preimage_closure] at ha
  apply ((mem_closure_iff_frequently.mp ha.2).and_eventually (c.open_target.mem_nhds hy)).mono
  rintro z ⟨hz,ht⟩
  have hp := (c.symm.continuousAt ht).eventually (isOpen_interior.mem_nhds hz)
  filter_upwards [c.open_target.mem_nhds ht,hp] with w hw hw'
  exact he w hw (interior_subset hw')

theorem Realizes.dg (hΦ : Realizes B Φ) (hB : Admissible B)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    (i j : Fin d) (v : Vec d) :
    let φ := chartMap p Φ
    let L := fderiv ℝ φ y
    let N := fderiv ℝ (fderiv ℝ φ) y
    fderiv ℝ (fun w ↦ metric B p w i j) y v =
      ⟪L (axis i), N v (axis j)⟫ + ⟪N v (axis i), L (axis j)⟫ := by
  let φ := chartMap p Φ
  let g := fun w ↦ ⟪fderiv ℝ φ w (axis i), fderiv ℝ φ w (axis j)⟫
  have hd := hΦ.regular hy
  have h2 : ContDiffAt ℝ 2 φ y := hd.of_le (by simp)
  have hd' : ContDiffAt ℝ 1 (fderiv ℝ φ) y := h2.fderiv_right (by norm_num)
  have h1 : ContDiffAt ℝ 1 g y :=
    (hd'.clm_apply contDiffAt_const).inner ℝ (hd'.clm_apply contDiffAt_const)
  have hf : ContDiffAt ℝ 1 (fun w ↦ metric B p w i j) y :=
    ((hB.2.2.2.2.1 p i j).contDiffAt
      ((chartAt (Vec d) p).open_target.mem_nhds hy)).of_le (by simp)
  have he := c1_germ_limit hf h1 (hB.chart_germ hy hx (fun _ ht hd ↦ hΦ.entry ht hd i j))
  dsimp only
  rw [he]
  exact DFunLike.congr_fun ((c2_direction h2 (axis i)).inner ℝ
    (c2_direction h2 (axis j))).fderiv v

end RobustWave
