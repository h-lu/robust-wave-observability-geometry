module

public import Solution.LorentzMixed

/-! The invariant Hessian in the commutator agrees with the product-connection Hessian in the frozen definition. The sharp vector has negative time component. -/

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

theorem quad_expanded (hB : Admissible B) (ha : Reg d a) (hg : Reg d g)
    (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    let c := chartAt (Vec d) p
    let u := chartGrad B p ((fun x ↦ g (z.1,x)) ∘ c.symm) (c z.2)
    quad B a g z = spaceHess B p (c z.2) ((fun x ↦ a (z.1,x)) ∘ c.symm) u u -
      2 * dt g z * dot B (dt a) g z + dt g z^2 * dt (dt a) z := by
  dsimp only
  have hr := hB.rellich_chart hz (space_reg ha z.1) (space_reg hg z.1)
  dsimp only [rellichTerm] at hr
  rw [quad,G,G,dot_G hB ha hg,dot_G hB hg hg,G_dt hB ha hg,G_dt hB hg hg,
    dot_symm B a (dt g),dot_symm B g (dt g)]
  unfold dot
  linarith only [hr]

omit [MeasurableSpace X] in
theorem dt_second (ha : Reg d a) {w : ℝ × Vec d}
    (hw : w.2 ∈ (chartAt (Vec d) p).target) (v : ℝ × Vec d) :
    fderiv ℝ (fderiv ℝ (a ∘ decode p)) w v (1,0) =
      fderiv ℝ (dt a ∘ decode p) w v := by
  have hh : dt a ∘ decode p =ᶠ[𝓝 w] fun y ↦ fderiv ℝ (a ∘ decode p) y (1,0) := by
    filter_upwards [continuousAt_snd.eventually
      ((chartAt (Vec d) p).open_target.eventually_mem hw)] with y hy
    exact dt_at_coord ha hy y.1
  rw [hh.fderiv_eq,c2_second ((decoded_smooth ha hw).of_le (by simp))]

omit [MeasurableSpace X] in
theorem spatial_second (ha : Reg d a) {w : ℝ × Vec d}
    (hw : w.2 ∈ (chartAt (Vec d) p).target) (v u : Vec d) :
    fderiv ℝ (fderiv ℝ (a ∘ decode p)) w (0,v) (0,u) =
      fderiv ℝ (fderiv ℝ ((fun x ↦ a (w.1,x)) ∘ (chartAt (Vec d) p).symm)) w.2 v u := by
  let c := chartAt (Vec d) p
  have he : (fun y ↦ spatialDiff p a y u) =ᶠ[𝓝 w]
      fun y ↦ fderiv ℝ (a ∘ decode p) y (0,u) := by
    filter_upwards [continuousAt_snd.eventually (c.open_target.eventually_mem hw)] with y hy
    exact DFunLike.congr_fun (spatialDiff_eq ha hy) u
  have hg := ((spatialDiff_reg ha hw).differentiableAt (by simp)).hasFDerivAt
  have hh := hg.clm_apply (hasFDerivAt_const u w)
  rw [← c2_second ((decoded_smooth ha hw).of_le (by simp)),← he.fderiv_eq,hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,add_apply,
    ContinuousLinearMap.flip_apply]
  exact (spatialDiff_second ha hw v u).symm

def dir (B : Body d X) (p : X) (g : ℝ × X → ℝ) (z : ℝ × X) :=
  (-dt g z, chartGrad B p ((fun x ↦ g (z.1,x)) ∘ (chartAt (Vec d) p).symm)
    (chartAt (Vec d) p z.2))

omit [MeasurableSpace X] in
theorem chart_dx (ha : Reg d a) {w : ℝ × Vec d}
    (hw : w.2 ∈ (chartAt (Vec d) p).target) (v : Vec d) :
    fderiv ℝ (a ∘ decode p) w (0,v) =
      fderiv ℝ ((fun x ↦ a (w.1,x)) ∘ (chartAt (Vec d) p).symm) w.2 v :=
  (DFunLike.congr_fun (spatialDiff_eq ha hw) v).symm

theorem split_hess (B : Body d X) (ha : Reg d a) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (r : ℝ) (u : Vec d) :
    let c := chartAt (Vec d) p
    hess B p (localField p a) (coord p z) (r,u) (r,u) =
      spaceHess B p (c z.2) ((fun x ↦ a (z.1,x)) ∘ c.symm) u u +
      2*r*fderiv ℝ ((fun x ↦ dt a (z.1,x)) ∘ c.symm) (c z.2) u + r^2*dt (dt a) z := by
  let c := chartAt (Vec d) p
  have hy : (coord p z).2 ∈ c.target := c.map_source hz
  have hh : ContDiffAt ℝ 2 (a ∘ decode p) (coord p z) := (decoded_smooth ha hy).of_le (by simp)
  have hm : fderiv ℝ (fderiv ℝ (a ∘ decode p)) (coord p z) (1,0) (0,u) =
      fderiv ℝ (fderiv ℝ (a ∘ decode p)) (coord p z) (0,u) (1,0) := (hh.isSymmSndFDerivAt (by norm_num)).eq _ _
  have he : (r,u) = r • ((1:ℝ),(0 : Vec d)) + (0,u) := by simp
  change hess B p (a ∘ decode p) (coord p z) _ _ = _
  rw [hess,c2_second hh,he]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,Prod.snd_add]
  rw [hm,
    dt_second ha hy,dt_second ha hy,spatial_second ha hy,
    chart_dx (dt_reg ha) hy,← dt_coord (dt_reg ha) hz,chart_dx ha hy]
  dsimp [spaceHess,coord]
  rw [smul_zero,zero_add]
  ring

theorem quad_chart (hB : Admissible B) (ha : Reg d a) (hg : Reg d g)
    (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    quad B a g z = hess B p (localField p a) (coord p z) (dir B p g z) (dir B p g z) := by
  rw [quad_expanded hB ha hg hz,dir,split_hess B ha hz,dot,
    gradDot_chart B hz (space_reg (dt_reg ha) z.1 _) (space_reg hg z.1 _)]
  ring

end Lorentz

end RobustWave
