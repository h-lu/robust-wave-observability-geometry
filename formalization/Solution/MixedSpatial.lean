module

public import Solution.NormIdentities

/-! Time differentiation commutes with taking spatial differentials. Compute the time derivative of the spatial Dirichlet pairing using symmetry of the Fréchet Hessian. -/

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

omit [MeasurableSpace X] in
theorem dt_at_coord (hw : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    (hy : y ∈ (chartAt (Vec d) p).target) (t : ℝ) :
    dt W (t,(chartAt (Vec d) p).symm y) = fderiv ℝ (W ∘ decode p) (t,y) (1,0) := by
  have he := dt_coord hw (z := (t,(chartAt (Vec d) p).symm y)) ((chartAt (Vec d) p).map_target hy)
  simpa only [coord,(chartAt (Vec d) p).right_inv hy] using he

omit [MeasurableSpace X] in
theorem dt_spatialDiff (hw : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    (hy : y ∈ (chartAt (Vec d) p).target) (t : ℝ) (a : Vec d) :
    HasDerivAt (fun r ↦ spatialDiff p W (r,y) a) (spatialDiff p (dt W) (t,y) a) t := by
  let H := W ∘ decode (d := d) p
  have h : ContDiffAt ℝ 2 H (t,y) :=
    (decoded_smooth hw (r := (t,y)) hy).of_le (by simp)
  have hm : (fun z ↦ dt W (t,(chartAt (Vec d) p).symm z)) =ᶠ[𝓝 y]
      (fun z ↦ fderiv ℝ H (t,z) (1,0)) :=
    ((chartAt (Vec d) p).open_target.eventually_mem hy).mono fun _ hz ↦ dt_at_coord hw hz t
  have hf := (c2_direction h (1,0)).comp y (f := fun z : Vec d ↦ (t,z))
    ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y))
  have he : spatialDiff p (dt W) (t,y) a = fderiv ℝ (fderiv ℝ H) (t,y) (1,0) (0,a) := by
    change fderiv ℝ (fun z ↦ dt W (t,(chartAt (Vec d) p).symm z)) y a = _
    rw [hm.fderiv_eq]
    exact (DFunLike.congr_fun hf.fderiv a).trans ((h.isSymmSndFDerivAt (by norm_num)).eq _ _)
  have hh := (c2_direction h (0,a)).comp_hasDerivAt t (f := fun r : ℝ ↦ (r,y))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  rw [he]
  apply HasDerivAt.congr_of_eventuallyEq hh
  exact .of_forall fun r ↦ DFunLike.congr_fun (spatialDiff_eq hw (r := (r,y)) hy) a

theorem jointPair_deriv (B : Body d X) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hv : ContMDiff (Iₛ d) (Iₑ n) ∞ v) (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ jointPair B w v (s,x))
      (jointPair B w (dt v) (t,x) + jointPair B (dt w) v (t,x)) t := by
  let y := chartAt (Vec d) x x
  have hy := mem_chart_target (Vec d) x
  have hh (i j : Fin d) := ((dt_spatialDiff hw hy t (axis i)).inner ℝ
    (dt_spatialDiff hv hy t (axis j))).const_mul ((metric B x y)⁻¹ i j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hh i j
  simpa only [mul_add,Finset.sum_add_distrib] using! hs

end RobustWave
