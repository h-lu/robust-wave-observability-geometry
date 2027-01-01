module

public import Solution.Revolve

/-! Trace of the spatial Hessian of an axisymmetric function on the complement of the rotation axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

theorem sweep_diff (h : 0 < radius i x) (t : ℝ) (j : Fin d) :
    fderiv ℝ (sweep i t) x (axis j) =
      δ (axis j) (radius i) x • er + axis j i • ea := by
  have hd := (radius_reg h).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.prodMk ((axial i).hasFDerivAt.prodMk (hasFDerivAt_const t x))
  unfold sweep
  erw [hh.fderiv]
  ext <;> simp [er,ea,axial,δ]

theorem sweep_second (h : 0 < radius i x) (t : ℝ) (j : Fin d) :
    fderiv ℝ (fun y ↦ fderiv ℝ (sweep i t) y (axis j)) x (axis j) =
      δ₂ (axis j) (axis j) (radius i) x • er := by
  have he : (fun y ↦ fderiv ℝ (sweep i t) y (axis j)) =ᶠ[𝓝 x]
      fun y ↦ δ (axis j) (radius i) y • er + axis j i • ea := by
    filter_upwards [((radius_cont i).tendsto x).eventually (lt_mem_nhds h)] with y hy
    exact sweep_diff hy t j
  have hd := (δ_regAt (radius_reg h) (axis j)).differentiableAt (by simp)
  rw [he.fderiv_eq,((hd.hasFDerivAt.smul_const er).add_const (axis j i • ea)).fderiv]
  rfl

theorem sweep_diag (h : 0 < radius i x) (hu : ContDiffAt ℝ ∞ u (sweep i t x)) (j : Fin d) :
    δ₂ (axis j) (axis j) (u ∘ sweep i t) x =
      δ (axis j) (radius i) x ^ 2 * δ₂ er er u (sweep i t x) +
      (if i = j then δ₂ ea ea u (sweep i t x) else 0) +
      δ₂ (axis j) (axis j) (radius i) x * δ er u (sweep i t x) := by
  rw [second_comp hu (sweep_reg _ h),sweep_second h,sweep_diff h,second_pair hu,
    map_smul,smul_eq_mul,axis_apply]
  by_cases hij : i = j
  · subst j
    rw [radius_axis h]; simp [δ]
  simp [hij,δ]

theorem sweep_lap (h : 0 < radius i x) (hu : ContDiffAt ℝ ∞ u (sweep i t x)) :
    ∑ j : Fin d, δ₂ (axis j) (axis j) (u ∘ sweep i t) x =
      δ₂ er er u (sweep i t x) + δ₂ ea ea u (sweep i t x) +
      (d-2 : ℝ)/radius i x * δ er u (sweep i t x) := by
  simp only [sweep_diag h hu,Finset.sum_add_distrib,← Finset.sum_mul,radius_gradient h,
    radius_lap h]
  simp

def rotate (i : Fin d) (a : Vec d) (b : ℝ) (z : ℝ × Vec d) :=
  sweep i (z.1+b) (z.2-a)

theorem rotate_reg (h : 0 < radius i (z.2-a)) (b : ℝ) :
    ContDiffAt ℝ ∞ (rotate i a b) z :=
  ((radius_reg h).comp z (contDiffAt_snd.sub contDiffAt_const)).prodMk
    (((axial i).contDiff.contDiffAt.comp z (contDiffAt_snd.sub contDiffAt_const)).prodMk
      (contDiffAt_fst.add contDiffAt_const))

def scalarBox (f : ℝ × Vec d → ℝ) (z : ℝ × Vec d) :=
  (∑ j : Fin d, δ₂ (axis j) (axis j) (fun y ↦ f (z.1,y)) z.2) -
    δ₂ (1 : ℝ) 1 (fun t ↦ f (t,z.2)) z.1

theorem rotate_box (h : 0 < radius i (z.2-a)) (hu : ContDiffAt ℝ ∞ u (rotate i a b z)) :
    scalarBox (u ∘ rotate i a b) z = plain 1 u (rotate i a b z) +
      (d-2 : ℝ)/radius i (z.2-a) * δ er u (rotate i a b z) := by
  have hh (j : Fin d) : Carries (fun y ↦ y-a) (axis j) (axis j) := by
    refine ⟨by fun_prop,fun y ↦ ?_⟩
    rw [fderiv_sub_const,fderiv_fun_id]
    rfl
  have ht : Carries (fun t : ℝ ↦ sweep i (t+b) (z.2-a)) 1 et := by
    refine ⟨by unfold sweep; fun_prop,fun t ↦ ?_⟩
    unfold sweep
    erw [((hasFDerivAt_const _ t).prodMk ((hasFDerivAt_const _ t).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) t).add_const b))).fderiv]
    rfl
  have hu' : ContDiffAt ℝ ∞ u (sweep i (z.1+b) (z.2-a)) := hu
  change (∑ j : Fin d, δ₂ (axis j) (axis j)
    ((u ∘ sweep i (z.1+b)) ∘ (fun y ↦ y-a)) z.2) -
    δ₂ (1 : ℝ) 1 (u ∘ (fun t : ℝ ↦ sweep i (t+b) (z.2-a))) z.1 = _
  rw [ht.second hu']
  have hd := hu'.comp (z.2-a) (sweep_reg (z.1+b) h)
  simp only [(hh _).second hd,sweep_lap h hu',plain,rotate]
  ring

end Layers

end RobustWave
