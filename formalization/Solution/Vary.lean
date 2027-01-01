module

public import Solution.LocalTest

/-! Linear variation of smooth tests and persistence of strict inequalities in a patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Variation
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : A → ℝ} {z : A} {k : ℕ∞ω}

def vary (r : ℝ) (f g : A → ℝ) (x : A) := f x + r * g x

theorem vary_regular (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) (r : ℝ) :
    ContDiffAt ℝ k (vary r f g) z := hf.add (contDiffAt_const.mul hg)

theorem vary_diff (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (r : ℝ)
    (v : A) : fderiv ℝ (vary r f g) z v = fderiv ℝ f z v + r * fderiv ℝ g z v := by
  exact DFunLike.congr_fun (hf.hasFDerivAt.fun_add (hg.hasFDerivAt.const_mul r)).fderiv v

theorem vary_second (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (r : ℝ)
    (u v : A) :
    fderiv ℝ (fun a ↦ fderiv ℝ (vary r f g) a v) z u =
      fderiv ℝ (fun a ↦ fderiv ℝ f a v) z u +
      r * fderiv ℝ (fun a ↦ fderiv ℝ g a v) z u := by
  have he : (fun a ↦ fderiv ℝ (vary r f g) a v) =ᶠ[𝓝 z]
      vary r (fun a ↦ fderiv ℝ f a v) (fun a ↦ fderiv ℝ g a v) := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with a ha hb
    exact vary_diff (ha.differentiableAt (by norm_num)) (hb.differentiableAt (by norm_num)) r v
  rw [he.fderiv_eq]
  exact vary_diff (c2_direction hf v).differentiableAt (c2_direction hg v).differentiableAt r u
end Variation
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}

variable {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

theorem vary_hess (B : Body d X) (p : X)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (r : ℝ)
    (u v : ℝ × Vec d) :
    hess B p (vary r f g) z u v = hess B p f z u v + r * hess B p g z u v := by
  rw [hess,hess,hess,vary_second hf hg,vary_diff (hf.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num))]
  ring

variable [IsManifold (Iₑ d) ∞ X]

theorem LightAt.vary_near (hl : LightAt B p f z) (hB : Admissible B)
    (hz : z.2 ∈ (chartAt (Vec d) p).target)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    ∀ᶠ a : ℝ × ℝ × Vec d in 𝓝 (0,z), LightAt B p (vary a.1 f g) a.2 := by
  let A := ℝ × ℝ × Vec d
  let Z := fun a : A × Vec d ↦ a.1.2
  let V := fun a : A × Vec d ↦ ((1:ℝ),a.2)
  refine hB.eventually_unit (p := p) (r := fun a : A ↦ a.2.2)
    (continuous_snd.snd.continuousAt) hz (P := fun a v ↦
      0 < hess B p (vary a.1 f g) a.2 (1,v) (1,v)) ?_
  intro v hv
  let a : A × Vec d := ((0,z),v)
  have hZ : ContinuousAt Z a := continuous_fst.snd.continuousAt
  have hV : ContinuousAt V a := (continuous_const.prodMk continuous_snd).continuousAt
  have hc := (hB.hess_cont hZ hz hV hV hf).add (continuous_fst.fst.continuousAt.mul
    (hB.hess_cont hZ hz hV hV hg))
  have h0 : 0 < hess B p f z (1,v) (1,v) + 0 * hess B p g z (1,v) (1,v) := by
    simpa using hl v hv
  filter_upwards [hc.eventually (lt_mem_nhds h0),
    hZ.eventually (hf.eventually (by simp)), hZ.eventually (hg.eventually (by simp))]
    with w hw hf' hg'
  rw [vary_hess B p hf' hg']
  exact hw

theorem LightAt.near (hl : LightAt B p f z) (hB : Admissible B)
    (hz : z.2 ∈ (chartAt (Vec d) p).target) (hf : ContDiffAt ℝ 2 f z) :
    ∀ᶠ a in 𝓝 z, LightAt B p f a := by
  have hc : ContinuousAt (fun u ↦ ((0:ℝ),u)) z := continuousAt_const.prodMk_nhds continuousAt_id
  have he : vary 0 f f = f := by ext; simp [vary]
  simpa only [he] using hc.eventually (hl.vary_near hB hz hf hf)

end RobustWave
