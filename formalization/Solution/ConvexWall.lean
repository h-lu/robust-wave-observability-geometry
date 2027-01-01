module

public import Solution.FiniteArea
public import Solution.DiskGeometry

/-! Convex Euclidean walls meet the all-defining-functions condition. The unit disk is admissible. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
variable {d : ℕ} {Ω : Set (Vec d)}

theorem flat_wall_variation {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x v : Vec d) :
    HasDerivAt (deriv (fun s : ℝ ↦ ρ (x+s • v)))
      (hess (flat Ω) x (fun z ↦ ρ z.2) (0,x) (0,v) (0,v)) 0 := by
  let f : ℝ × Vec d → ℝ := fun z ↦ ρ z.2
  let c := fun s : ℝ ↦ ((0 : ℝ),x+s • v)
  have hf : ContDiff ℝ ∞ f := hρ.comp contDiff_snd
  have hc (s : ℝ) : HasDerivAt c ((0:ℝ),v) s := by
    apply (hasDerivAt_const s (0:ℝ)).prodMk
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have he := curve_deriv ((hf.contDiffAt (x := c 0)).of_le (by simp)) (.of_forall hc)
    (hasDerivAt_const (0:ℝ) ((0:ℝ),v))
  rw [flat_hess]
  simpa only [c,f,Function.comp_def,zero_smul,add_zero,map_zero] using he

theorem weakWall_of_convex (hcv : Convex ℝ (closure Ω)) : WeakWall (flat Ω) := by
  intro x hx ρ hρ v _
  dsimp only
  intro hv
  change ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ closure Ω ↔ ρ y ≤ 0 at hρ
  obtain ⟨hd,hz,_,he⟩ := hρ
  change fderiv ℝ ρ x v = 0 at hv
  change 0 ≤ hess (flat Ω) x (fun z ↦ ρ z.2) (0,x) (0,v) (0,v)
  by_contra! h
  let F := fun s : ℝ ↦ ρ (x+s • v)
  have hd' (s : ℝ) : HasDerivAt F (deriv F s) s := by
    apply DifferentiableAt.hasDerivAt
    exact (hd.differentiable (by simp) _).comp s
      (((hasDerivAt_id' s).smul_const v).const_add x).differentiableAt
  have h0 : deriv F 0 = 0 := by
    have h' := (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (ray_hasDerivAt x v)
    simpa [Function.comp_def,hv,F] using h'.deriv
  have hh := strict_rises (fun s ↦ (hd' s).fun_neg) (flat_wall_variation hd x v).fun_neg
    (neg_pos.mpr h) (by simp [h0])
  have hi : ∀ᶠ y in 𝓝 x, ρ y < 0 → y ∈ interior (closure Ω) := by
    filter_upwards [he.eventually_nhds] with y hy hp
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hy,hd.continuous.continuousAt.eventually (gt_mem_nhds hp)]
      with z hz' hn
    exact hz'.mpr (le_of_lt hn)
  obtain ⟨s,⟨hs,hs'⟩,h1,h2⟩ := (hh.and (((ray_tendsto x v).eventually hi).and
    ((ray_tendsto x (-v)).eventually hi))).exists
  have hi1 := h1 (by simpa [F,hz] using hs)
  have hi2 := h2 (by simpa [F,hz] using hs')
  rw [smul_neg,← sub_eq_add_neg] at hi2
  have hi' := hcv.interior.midpoint_mem hi1 hi2
  rw [midpoint_add_sub] at hi'
  exact hx.2 hi'

theorem disk_smooth : SmoothDomain (ball (0:Vec 2) 1) := by
  refine ⟨le_rfl,isOpen_ball,isBounded_ball,
    (convex_ball _ _).isConnected ⟨_,mem_ball_self zero_lt_one⟩,?_⟩
  intro x hx
  rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hx
  have hw := diskDef_wall hx
  refine ⟨diskDef,hw.1,hw.2.1,hw.2.2.1,.of_forall fun y ↦ ?_⟩
  rw [mem_ball,dist_zero_right,diskDef]
  constructor <;> intro h <;> nlinarith [norm_nonneg y]

theorem disk_admissible : Admissible disk := disk_smooth.admissible
theorem disk_weakWall : WeakWall disk := weakWall_of_convex (convex_ball _ _).closure

end RobustWave
