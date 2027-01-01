module

public import Solution.LorentzHessian

/-! Commutation of the time derivative with the metric Laplacian by taking mixed derivatives twice in a fixed chart. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

omit [MeasurableSpace X] in
theorem spatialDiff_t (ha : Reg d a) {r : ℝ × Vec d} (hy : r.2 ∈ (chartAt (Vec d) p).target) :
    fderiv ℝ (spatialDiff p a) r (1,0) = spatialDiff p (dt a) r := by
  have hh := ((spatialDiff_reg ha hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    r.1 (f := fun t : ℝ ↦ (t,r.2)) ((hasDerivAt_id' r.1).prodMk (hasDerivAt_const r.1 r.2))
  apply ContinuousLinearMap.ext
  intro u
  simpa using (hh.clm_apply (hasDerivAt_const r.1 u)).unique (dt_spatialDiff ha hy r.1 u)

omit [MeasurableSpace X] in
theorem spatialDiff_time_second (ha : Reg d a) (hy : y ∈ (chartAt (Vec d) p).target)
    (t : ℝ) (u v : Vec d) :
    HasDerivAt (fun s ↦ fderiv ℝ (spatialDiff p a) (s,y) (0,u) v)
      (fderiv ℝ (spatialDiff p (dt a)) (t,y) (0,u) v) t := by
  let D := spatialDiff (d := d) p a
  have hs : ContDiffAt ℝ 2 D (t,y) := (spatialDiff_reg ha hy).of_le (by simp)
  have he : spatialDiff p (dt a) =ᶠ[𝓝 (t,y)] (fun r ↦ fderiv ℝ D r (1,0)) :=
    (continuousAt_snd.eventually ((chartAt (Vec d) p).open_target.eventually_mem hy)).mono
      fun r hr ↦ (spatialDiff_t ha hr).symm
  rw [he.fderiv_eq,c2_second hs,(hs.isSymmSndFDerivAt (by norm_num)).eq]
  have hh := (c2_direction hs (0,u)).comp_hasDerivAt t (f := fun s : ℝ ↦ (s,y))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  simpa using! hh.clm_apply (hasDerivAt_const t v)

theorem dt_spaceLap (B : Body d X) (ha : Reg d a) : dt (spaceLap B a) = spaceLap B (dt a) := by
  funext z
  let p := z.2
  let c := chartAt (Vec d) p
  let y := c p
  have hy : y ∈ c.target := mem_chart_target _ _
  let f := fun (g : ℝ × X → ℝ) (t : ℝ) (i j : Fin d) ↦
    (metric B p y)⁻¹ i j * (fderiv ℝ (spatialDiff p g) (t,y) (0,axis i) (axis j) -
      spatialDiff p g (t,y) (gamma B p y (axis i) (axis j)))
  have he (g : ℝ × X → ℝ) (hg : Reg d g) (s : ℝ) :
      spaceLap B g (s,p) = ∑ i, ∑ j, f g s i j := by
    rw [spaceLap,lap_at_center B p ((field_reg_at (mem_chart_source _ _) (space_reg hg s p)).of_le (by simp))]
    unfold chartLap metricTrace
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun a ↦ (metric B p y)⁻¹ i j * (a -
      spatialDiff p g (s,y) (gamma B p y (axis i) (axis j))))
      (spatialDiff_second hg (r := (s,y)) hy (axis i) (axis j))
  have h (i j : Fin d) : HasDerivAt (fun s ↦ f a s i j) (f (dt a) z.1 i j) z.1 :=
    ((spatialDiff_time_second ha hy z.1 (axis i) (axis j)).sub
      (dt_spatialDiff ha hy z.1 _)).const_mul _
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ h i j
  change deriv (fun t ↦ spaceLap B a (t,p)) z.1 = spaceLap B (dt a) (z.1,p)
  simp_rw [he a ha,he (dt a) (dt_reg ha)]
  exact hd.deriv

theorem lap_diff (B : Body d X) {a g : X → ℝ}
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g) (x : X) :
    lap B (a-g) x = lap B a x - lap B g x := by
  let c := chartAt (Vec d) x
  let y := ((0:ℝ),c x)
  let f := fun (u : X → ℝ) (z : ℝ × Vec d) ↦ u (c.symm z.2)
  have h (u : X → ℝ) (hu : ContMDiff (Iₑ d) Iᵣ ∞ u) : ContDiffAt ℝ 2 (f u) y :=
    ((field_reg_at (mem_chart_source _ _) (hu x)).of_le (m := 2) (by simp)).comp y (f := (@Prod.snd ℝ (Vec d))) contDiffAt_snd
  have he : f (a-g) = vary (-1) (f a) (f g) := by
    funext z
    simp [f,vary,sub_eq_add_neg]
  unfold lap
  simp only [← Finset.sum_sub_distrib,← smul_sub]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (_ • ·) ?_
  change hess B x (f (a-g)) y _ _ = _
  rw [he,vary_hess B x (h a ha) (h g hg)]
  simp only [f,c,y,neg_one_mul,sub_eq_add_neg]

theorem lap_scale (B : Body d X) {a : X → ℝ}
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (l : ℝ) (x : X) :
    lap B (fun y ↦ l*a y) x = l * lap B a x :=
  lap_map B (l • ContinuousLinearMap.id ℝ ℝ) (ha x)

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem dt_diff (ha : Reg d a) (hg : Reg d g) : dt (a-g) = dt a - dt g :=
  funext fun z ↦ ((time_hasDeriv ha z.1 z.2).sub (time_hasDeriv hg z.1 z.2)).deriv

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem dt_scale (ha : Reg d a) (l : ℝ) :
    dt (fun z ↦ l * a z) = fun z ↦ l * dt a z :=
  funext fun z ↦ ((time_hasDeriv ha z.1 z.2).const_mul l).deriv

theorem dt_box (hB : Admissible B) (ha : Reg d a) :
    dt (box B a) = box B (dt a) := by
  change dt (spaceLap B a - dt (dt a)) = _
  rw [dt_diff (hB.spaceLap_reg ha) (dt_reg (dt_reg ha)),dt_spaceLap B ha]
  rfl

theorem box_diff (B : Body d X) (ha : Reg d a) (hg : Reg d g) :
    box B (a-g) = box B a - box B g := by
  funext z
  have he : spaceLap B (a-g) z = spaceLap B a z - spaceLap B g z :=
    lap_diff B (space_reg ha z.1) (space_reg hg z.1) z.2
  rw [Pi.sub_apply,box,box,box,he,dt_diff ha hg,dt_diff (dt_reg ha) (dt_reg hg),Pi.sub_apply]
  ring

theorem box_scale (B : Body d X) (ha : Reg d a) (l : ℝ) :
    box B (fun z ↦ l * a z) = fun z ↦ l * box B a z := by
  funext z
  have he : spaceLap B (fun z ↦ l * a z) z = l * spaceLap B a z :=
    lap_scale B (space_reg ha z.1) l z.2
  rw [box,box,he,dt_scale ha,dt_scale (dt_reg ha),mul_sub]

end Lorentz

end RobustWave
