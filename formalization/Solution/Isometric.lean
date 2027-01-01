module

public import Solution.Metric

/-! The differential of a realization in preferred coordinates, including wall points. -/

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
variable [IsManifold (Iₑ d) ∞ X] {Φ : X → Vec d} {y : Vec d}

/-- The two differential hypotheses inside ExposedEuclidean, on exactly D. -/
structure Realizes (B : Body d X) (Φ : X → Vec d) : Prop where
  smooth : ContMDiff (Iₑ d) (Iₑ d) ∞ Φ
  preserves : ∀ x ∈ B.D, ∀ v w : TangentSpace (Iₑ d) x,
    let L := (NormedSpace.fromTangentSpace (Φ x)).toContinuousLinearMap.comp
      (mfderiv (Iₑ d) (Iₑ d) Φ x)
    B.g.inner x v w = ⟪L v, L w⟫

def chartMap (p : X) (Φ : X → Vec d) := Φ ∘ (chartAt (Vec d) p).symm

theorem Realizes.regular (hΦ : Realizes B Φ)
    (hy : y ∈ (chartAt (Vec d) p).target) :
    ContDiffAt ℝ ∞ (chartMap p Φ) y := by
  have he : ContMDiffAt (Iₑ d) (Iₑ d) ∞ (chartAt (Vec d) p).symm y :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt (Vec d) p).open_target.mem_nhds hy)
  exact ((hΦ.smooth _).comp y he).contDiffAt

theorem Realizes.dot (hΦ : Realizes B Φ)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    (u v : Vec d) :
    let e := (mfderiv (Iₑ d) (Iₑ d) (chartAt (Vec d) p).symm y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
    B.g.inner ((chartAt (Vec d) p).symm y) (e u) (e v) =
      ⟪fderiv ℝ (chartMap p Φ) y u, fderiv ℝ (chartMap p Φ) y v⟫ := by
  have he := (mdifferentiable_chart (I := Iₑ d) p).mdifferentiableAt_symm hy
  have h := mfderiv_comp y ((hΦ.smooth _).mdifferentiableAt (by simp)) he
  rw [mfderiv_eq_fderiv] at h
  dsimp only
  rw [hΦ.preserves _ hx]
  dsimp only [chartMap]
  apply congrArg₂ (inner ℝ)
  · exact (DFunLike.congr_fun h ((NormedSpace.fromTangentSpace y).symm u)).symm
  · exact (DFunLike.congr_fun h ((NormedSpace.fromTangentSpace y).symm v)).symm

theorem Realizes.entry (hΦ : Realizes B Φ)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    (i j : Fin d) :
    metric B p y i j =
      ⟪fderiv ℝ (chartMap p Φ) y (axis i), fderiv ℝ (chartMap p Φ) y (axis j)⟫ :=
  hΦ.dot hy hx _ _

theorem Realizes.speed (hΦ : Realizes B Φ)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    (v : Vec d) :
    (∑ i, ∑ j, metric B p y i j * v i * v j) = ‖fderiv ℝ (chartMap p Φ) y v‖ ^ 2 := by
  exact (gram_form B (chartAt (Vec d) p).symm y v v).trans
    ((hΦ.dot hy hx v v).trans (real_inner_self_eq_norm_sq _))

theorem Realizes.bijective (hΦ : Realizes B Φ)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D) :
    Function.Bijective (fderiv ℝ (chartMap p Φ) y) := by
  suffices h : Function.Injective (fderiv ℝ (chartMap p Φ) y) from
    ⟨h,LinearMap.injective_iff_surjective (f := (fderiv ℝ (chartMap p Φ) y).toLinearMap) |>.mp h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have ht := ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective.ne hn)
  rw [map_zero] at ht
  have he := (chart_inv_injective hy).ne ht
  rw [map_zero] at he
  have hp := B.g.pos _ _ he
  have h := hΦ.dot hy hx v v
  rw [hv,inner_zero_left] at h
  exact hp.ne' h

end RobustWave
