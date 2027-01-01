module

public import Solution.Coorientation
public import Solution.Vary

/-! The universal sign convention in OutNegative and its stability along the wall. -/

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
variable {x : X} {y : Vec d}

variable [IsManifold (Iₑ d) ∞ X]

variable {σ : Vec d → ℝ} {f g : ℝ × X → ℝ}

theorem sharp_transport (B : Body d X) (h : y ∈ (changeChart x p).source)
    {l m : Vec d →L[ℝ] ℝ} {c : ℝ}
    (he : m = c • l.comp (fderiv ℝ (changeChart x p) y)) :
    fderiv ℝ (changeChart x p) y (sharp B x y m) =
      c • sharp B p (changeChart x p y) l := by
  apply gForm_ext B (changeChart_target h)
  intro u
  obtain ⟨v,rfl⟩ := (changeChart_bijective h).2 u
  rw [← form_change B h,map_smul (gForm B p (changeChart x p y)),smul_apply,
    sharp_apply B (p := x) h.1,sharp_apply B (changeChart_target h),he,smul_apply]
  rfl

theorem normal_transport (hs : x ∈ (chartAt (Vec d) p).source)
    (hd : DifferentiableAt ℝ ρ (chartAt (Vec d) p x))
    (hn : fderiv ℝ ρ (chartAt (Vec d) p x) ≠ 0)
    (hz : ρ (chartAt (Vec d) p x) = 0)
    (hsign : ∀ᶠ w in 𝓝 (chartAt (Vec d) p x), (chartAt (Vec d) p).symm w ∈ B.D ↔ ρ w ≤ 0)
    (hσ : DefinesWall B x σ) :
    let y := chartAt (Vec d) x x
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ (changeChart x p) y (sharp B x y (fderiv ℝ σ y)) =
      c • sharp B p (chartAt (Vec d) p x) (fderiv ℝ ρ (chartAt (Vec d) p x)) := by
  let y := chartAt (Vec d) x x
  let T := changeChart (d := d) x p
  have hy := changeChart_source hs
  have hc : T y = chartAt (Vec d) p x := changeChart_center x p
  have ht : DifferentiableAt ℝ T y := (changeChart_smooth hy).differentiableAt (by simp)
  rw [← hc] at hd hn hz hsign
  have hg : fderiv ℝ (ρ ∘ T) y ≠ 0 := by
    rw [fderiv_comp y hd ht]
    intro he
    apply hn
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (changeChart_bijective hy).2 v
    exact DFunLike.congr_fun he w
  have he : ∀ᶠ w in 𝓝 y, σ w ≤ 0 → (ρ ∘ T) w ≤ 0 := by
    filter_upwards [changeChart_inv hy,ht.continuousAt.eventually hsign,hσ.2.2.2]
      with w hw hw' hw''
    intro h
    apply hw'.mp
    rw [hw] at hw''
    exact hw''.mpr h
  obtain ⟨c,hc',h3⟩ := defining_proportional (hd.comp y ht) (hσ.1.differentiable (by simp) _)
    hz hσ.2.1 hg hσ.2.2.1 he
  rw [fderiv_comp y hd ht] at h3
  refine ⟨c,hc',?_⟩
  rw [← hc]
  exact sharp_transport B hy h3

/-- Outward derivative without normalization in a fixed chart centered at p. -/
def normalValue (B : Body d X) (p : X) (ρ : Vec d → ℝ) (f : ℝ × X → ℝ)
    (z : ℝ × X) :=
  let y := chartAt (Vec d) p z.2
  fderiv ℝ (localField p f) (z.1,y) (0,sharp B p y (fderiv ℝ ρ y))

theorem normalValue_transport
    (hs : x ∈ (chartAt (Vec d) p).source)
    (hd : DifferentiableAt ℝ ρ (chartAt (Vec d) p x))
    (hn : fderiv ℝ ρ (chartAt (Vec d) p x) ≠ 0)
    (hz : ρ (chartAt (Vec d) p x) = 0)
    (hsign : ∀ᶠ w in 𝓝 (chartAt (Vec d) p x), (chartAt (Vec d) p).symm w ∈ B.D ↔ ρ w ≤ 0)
    (hσ : DefinesWall B x σ) (hf : ContDiffAt ℝ 2 (localField p f) (t,chartAt (Vec d) p x)) :
    ∃ c : ℝ, 0 < c ∧ normalValue B x σ f (t,x) = c * normalValue B p ρ f (t,x) := by
  obtain ⟨c,hc,he⟩ := normal_transport hs hd hn hz hsign hσ
  refine ⟨c,hc,?_⟩
  have hh := changeChart_source hs
  have hf' : ContDiffAt ℝ 2 (localField p f) (t,changeChart x p (chartAt (Vec d) x x)) := by
    rw [changeChart_center]
    exact hf
  dsimp only [normalValue]
  rw [localField_change_deriv hh hf',he,changeChart_center]
  rw [show ∀ a : Vec d, ((0:ℝ),c • a) = c • ((0:ℝ),a) by intro a; simp,map_smul,smul_eq_mul]

variable {z : ℝ × X}

theorem normalValue_cont (hB : Admissible B)
    (hs : z.2 ∈ (chartAt (Vec d) p).source) (hρ : ContDiff ℝ ∞ ρ)
    (hf : ContDiffAt ℝ 2 (localField p f) (coord (d := d) p z)) :
    ContinuousAt (normalValue B p ρ f) z := by
  have hc := (coord_regular hs).continuousAt
  have hr := hc.snd
  have hn := hB.sharp_cont hr ((chartAt (Vec d) p).map_source hs)
    ((hρ.continuous_fderiv (by simp)).continuousAt.comp hr)
  have hd := (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact (hd.comp hc).clm_apply (continuousAt_const.prodMk_nhds hn)

theorem DefinesWall.sign_near (hρ : DefinesWall B p ρ) (hB : Admissible B) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier B.D → ∀ (s : ℝ) (f : ℝ × X → ℝ),
      ContDiffAt ℝ 2 (localField p f) (s,chartAt (Vec d) p x) →
      normalValue B p ρ f (s,x) < 0 → OutNegative B f s x := by
  filter_upwards [hρ.near hB] with x hx
  intro h s S hd hh σ hσ
  obtain ⟨c,hc,he⟩ := normalValue_transport hx.1 (hρ.1.differentiable (by simp) _) hx.2.1
    (hx.2.2.2 h) hx.2.2.1 hσ hd
  exact he.trans_lt (mul_neg_of_pos_of_neg hc hh)

theorem OutNegative.near (ho : OutNegative B f z.1 z.2) (hB : Admissible B)
    (hz : z.2 ∈ frontier B.D)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z)) :
    ∀ᶠ w in 𝓝 z, w.2 ∈ frontier B.D → OutNegative B f w.1 w.2 := by
  obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 z.2 hz
  have hs : z.2 ∈ (chartAt (Vec d) z.2).source := mem_chart_source _ _
  have hn : normalValue B z.2 ρ f z < 0 := ho ρ hρ
  filter_upwards [continuous_snd.continuousAt.eventually (hρ.sign_near hB),
    (normalValue_cont hB hs hρ.1 hf).eventually (gt_mem_nhds hn),
    (coord_regular hs).continuousAt.eventually (hf.eventually (by simp))] with w hw hn' hd'
  intro h
  exact hw h w.1 f hd' hn'

end RobustWave
