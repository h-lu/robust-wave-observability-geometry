module

public import Solution.Normals

/-! Strict Hessian and wall inequalities persist uniformly on compact sets under a smooth variation. -/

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

variable {z : ℝ × X} {f g : ℝ × X → ℝ}

def Lit (B : Body d X) (f : ℝ × X → ℝ) (z : ℝ × X) :=
  LightAt B z.2 (localField z.2 f) (coord z.2 z)

def Inward (B : Body d X) (f : ℝ × X → ℝ) (z : ℝ × X) :=
  OutNegative B f z.1 z.2

theorem lit_iff (B : Body d X) (f : ℝ × X → ℝ) (z : ℝ × X) :
    Lit B f z ↔ ∀ v : Vec d,
      let y := chartAt (Vec d) z.2 z.2
      (∑ i, ∑ j, metric B z.2 y i j * v i * v j) = 1 →
        0 < hess B z.2 (localField z.2 f) (z.1,y) (1,v) (1,v) := by
  simp only [Lit,LightAt,coord,gForm_apply]

theorem inward_iff (B : Body d X) (f : ℝ × X → ℝ) (z : ℝ × X) :
    Inward B f z ↔ ∀ ρ, DefinesWall B z.2 ρ → normalValue B z.2 ρ f z < 0 := .rfl

theorem Smooth.vary (hf : Smooth B b f) (hg : Smooth B b g) (r : ℝ) :
    Smooth B b (RobustWave.vary r f g) := by
  obtain ⟨U,ho,hh,hu⟩ := hf
  obtain ⟨V,ho',hh',hv⟩ := hg
  have hm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ r*x) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
  exact ⟨U ∩ V,ho.inter ho',subset_inter hh hh',
    (hu.mono inter_subset_left).add (hm.comp_contMDiffOn (hv.mono inter_subset_right))⟩

theorem normalValue_vary (B : Body d X) (ρ : Vec d → ℝ)
    (hf : ContDiffAt ℝ 2 (localField p f) (coord (d := d) p z))
    (hg : ContDiffAt ℝ 2 (localField p g) (coord (d := d) p z)) (r : ℝ) :
    normalValue B p ρ (vary r f g) z =
      normalValue B p ρ f z + r * normalValue B p ρ g z :=
  vary_diff (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)) _ _

variable [IsManifold (Iₑ d) ∞ X]

theorem Lit.vary_near (hl : Lit B f z) (hB : Admissible B)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z))
    (hg : ContDiffAt ℝ 2 (localField z.2 g) (coord (d := d) z.2 z)) :
    ∀ᶠ w : ℝ × ℝ × X in 𝓝 (0,z), Lit B (vary w.1 f g) w.2 := by
  have hs : z.2 ∈ (chartAt (Vec d) z.2).source := mem_chart_source _ _
  have hc : ContinuousAt (fun w : ℝ × ℝ × X ↦ coord (d := d) z.2 w.2) (0,z) :=
    (coord_regular hs).continuousAt.comp (x := ((0:ℝ),z)) (f := Prod.snd) continuousAt_snd
  have hu := (show LightAt B z.2 (localField z.2 f) (coord z.2 z) from hl).vary_near
    hB (mem_chart_target _ _) hf hg
  have hi : ∀ᶠ w : ℝ × ℝ × X in 𝓝 (0,z), w.2.2 ∈ (chartAt (Vec d) z.2).source :=
    continuous_snd.snd.continuousAt.eventually ((chartAt (Vec d) z.2).open_source.mem_nhds hs)
  filter_upwards [(continuousAt_fst.prodMk_nhds hc).eventually hu,hi,
    hc.eventually (hf.eventually (by simp)),hc.eventually (hg.eventually (by simp))]
    with w hw hs' hf' hg'
  exact LightAt.preferred (f := vary w.1 f g) hw hB hs' (vary_regular hf' hg' _)

theorem Inward.vary_near (ho : Inward B f z) (hB : Admissible B)
    (hz : z.2 ∈ frontier B.D)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z))
    (hg : ContDiffAt ℝ 2 (localField z.2 g) (coord (d := d) z.2 z)) :
    ∀ᶠ w : ℝ × ℝ × X in 𝓝 (0,z), w.2.2 ∈ frontier B.D → Inward B (vary w.1 f g) w.2 := by
  obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 z.2 hz
  have hs : z.2 ∈ (chartAt (Vec d) z.2).source := mem_chart_source _ _
  have hn : normalValue B z.2 ρ f z < 0 := ho ρ hρ
  have hc : ContinuousAt (fun w : ℝ × ℝ × X ↦ coord (d := d) z.2 w.2) (0,z) :=
    (coord_regular hs).continuousAt.comp (x := ((0:ℝ),z)) (f := Prod.snd) continuousAt_snd
  have hfc := (normalValue_cont hB hs hρ.1 hf).comp (x := ((0:ℝ),z)) continuousAt_snd
  have hgc := (normalValue_cont hB hs hρ.1 hg).comp (x := ((0:ℝ),z)) continuousAt_snd
  have hv := hfc.add (continuousAt_fst.mul hgc)
  have hneg : normalValue B z.2 ρ f z + 0 * normalValue B z.2 ρ g z < 0 := by simpa
  filter_upwards [hv.eventually (gt_mem_nhds hneg),hc.eventually (hf.eventually (by simp)),
    hc.eventually (hg.eventually (by simp)),
    continuous_snd.snd.continuousAt.eventually (hρ.sign_near hB)] with w hw hf' hg' hsign
  intro h
  apply hsign h _ (vary w.1 f g) (vary_regular hf' hg' _)
  exact (normalValue_vary B ρ hf' hg' w.1).trans_lt hw

theorem Lit.near (hl : Lit B f z) (hB : Admissible B)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z)) :
    ∀ᶠ w in 𝓝 z, Lit B f w := by
  have hc : ContinuousAt (fun w ↦ ((0:ℝ),w)) z := continuousAt_const.prodMk_nhds continuousAt_id
  have he : vary 0 f f = f := by ext; simp [vary]
  simpa only [he] using hc.eventually (hl.vary_near hB hf hf)

theorem Lit.uniform (hB : Admissible B) (hk : IsCompact H) (hs : H ⊆ J b ×ˢ B.D)
    (hf : Smooth B b f) (hg : Smooth B b g) (hl : ∀ z ∈ H, Lit B f z) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ H, Lit B (vary r f g) z := by
  apply hk.eventually_forall_of_forall_eventually
  intro z hz
  exact (hl z hz).vary_near hB ((hf.preferred (hs hz)).of_le (by simp))
    ((hg.preferred (hs hz)).of_le (by simp))

theorem Inward.uniform (hB : Admissible B) (hk : IsCompact E) (hs : E ⊆ J b ×ˢ B.D)
    (he : ∀ z ∈ E, z.2 ∈ frontier B.D)
    (hf : Smooth B b f) (hg : Smooth B b g) (hl : ∀ z ∈ E, Inward B f z) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ E, Inward B (vary r f g) z := by
  have hh : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ E, z.2 ∈ frontier B.D → Inward B (vary r f g) z := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    exact (hl z hz).vary_near hB (he z hz) ((hf.preferred (hs hz)).of_le (by simp))
      ((hg.preferred (hs hz)).of_le (by simp))
  exact hh.mono fun _ hr z hz ↦ hr _ hz (he z hz)

end RobustWave
