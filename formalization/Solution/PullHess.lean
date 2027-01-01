module

public import Solution.Connection

/-! Second-order chain rule and invariance of the product Hessian under the given realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Chain
variable {Y Z R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {g : Y → Z} {f : Z → R} {x : Y}

theorem c2_chain (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (u v : Y) :
    fderiv ℝ (fun y ↦ fderiv ℝ (f ∘ g) y v) x u =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (fderiv ℝ g x v)) (g x) (fderiv ℝ g x u) +
      fderiv ℝ f (g x) (fderiv ℝ (fun y ↦ fderiv ℝ g y v) x u) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := ((h.hasFDerivAt.comp x (hg.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
    (c2_direction hg v))
  have he : (fun y ↦ fderiv ℝ (f ∘ g) y v) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ f (g y) (fderiv ℝ g y v)) := by
    filter_upwards [hg.eventually (by simp), hg.continuousAt.eventually (hf.eventually (by simp))]
      with y hy hz
    exact DFunLike.congr_fun (fderiv_comp y (hz.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num))) v
  rw [c2_second hf,c2_second hg,(hd.congr_of_eventuallyEq he).fderiv,add_comm]
  rfl
end Chain

variable {d : ℕ}

/-- Product map using a time translation and a change of spatial coordinates. -/
def productMap {Y Z : Type*} (c : ℝ) (φ : Y → Z) (z : ℝ × Y) : ℝ × Z := (z.1 - c,φ z.2)

theorem productMap_reg {φ : Vec d → Vec d} {z : ℝ × Vec d}
    (h : ContDiffAt ℝ 2 φ z.2) (c : ℝ) : ContDiffAt ℝ 2 (productMap c φ) z :=
  (contDiffAt_fst.sub contDiffAt_const).prodMk (h.comp z contDiffAt_snd)

theorem productMap_deriv {φ : Vec d → Vec d} {z : ℝ × Vec d}
    (h : DifferentiableAt ℝ φ z.2) (c : ℝ) (w : ℝ × Vec d) :
    fderiv ℝ (productMap c φ) z w = (w.1,fderiv ℝ φ z.2 w.2) :=
  DFunLike.congr_fun (((hasFDerivAt_fst (p := z)).sub_const c).prodMk
    (h.hasFDerivAt.comp z hasFDerivAt_snd)).fderiv w

theorem productMap_second {φ : Vec d → Vec d} {z : ℝ × Vec d}
    (h : ContDiffAt ℝ 2 φ z.2) (c : ℝ) (u v : ℝ × Vec d) :
    fderiv ℝ (fun y ↦ fderiv ℝ (productMap c φ) y v) z u =
      (0,fderiv ℝ (fderiv ℝ φ) z.2 u.2 v.2) := by
  have he : (fun y ↦ fderiv ℝ (productMap c φ) y v) =ᶠ[𝓝 z]
      (fun y ↦ (v.1,fderiv ℝ φ y.2 v.2)) := by
    filter_upwards [continuous_snd.continuousAt.eventually (h.eventually (by simp))] with y hy
    exact productMap_deriv (hy.differentiableAt (by norm_num)) c v
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun ((hasFDerivAt_const v.1 z).prodMk
    ((c2_direction h v.2).comp z hasFDerivAt_snd)).fderiv u
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable [IsManifold (Iₑ d) ∞ X] {Φ : X → Vec d} {y : Vec d}

theorem Realizes.pull_hess {f : ℝ × Vec d → ℝ} (hΦ : Realizes B Φ) (hB : Admissible B)
    (hy : y ∈ (chartAt (Vec d) p).target) (hx : (chartAt (Vec d) p).symm y ∈ B.D)
    (c : ℝ) (hf : ContDiffAt ℝ 2 f (t-c,chartMap p Φ y)) (u v : ℝ × Vec d) :
    let L := fderiv ℝ (chartMap p Φ) y
    hess B p (localField p (f ∘ productMap c Φ)) (t,y) u v =
      fderiv ℝ (fun a ↦ fderiv ℝ f a (v.1,L v.2)) (t-c,chartMap p Φ y) (u.1,L u.2) := by
  let φ := chartMap p Φ
  let z := (t,y)
  let g := productMap c φ
  have hφ : ContDiffAt ℝ 2 φ z.2 := (hΦ.regular hy).of_le (by simp)
  have hg : ContDiffAt ℝ 2 g z := productMap_reg hφ c
  have hf' : ContDiffAt ℝ 2 f (g z) := hf
  change hess B p (f ∘ g) z u v = _
  rw [hess,c2_chain hf' hg,fderiv_comp z (hf'.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply]
  simp only [g,productMap_second hφ,productMap_deriv (hφ.differentiableAt (by norm_num))]
  rw [hΦ.gamma_image hB hy hx,add_sub_cancel_right]
  rfl

end RobustWave
