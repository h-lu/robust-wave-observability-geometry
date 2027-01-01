module

public import Solution.Critical
public import Solution.Maximum

/-! Mutual exclusion in Proposition 2.2 for the full charted body and the actual wall sign. -/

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

variable [T2Space X] {f : ℝ × X → ℝ} {z : ℝ × X}

theorem Witness.no_critical_max (hw : Witness B b H E F)
    (hB : Admissible B) (hc : IsCompact F) (hz : z ∈ F) (hzD : z ∈ J b ×ˢ B.D)
    (ht : z.1 ∈ Ioo (-b) b) (he : ∀ᶠ x in 𝓝 z, x ∉ E) (hf : Smooth B b f)
    (hl : LightAt B z.2 (localField z.2 f) (coord z.2 z))
    (h0 : fderiv ℝ (localField z.2 f) (coord (d := d) z.2 z) = 0)
    (hm : IsMaxOn f F z) : False := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Vec d) X
  let p := z.2
  let c := coord (d := d) p
  have hs : z.2 ∈ (chartAt (Vec d) p).source := mem_chart_source _ _
  obtain ⟨g,hg,hlg,hg0,hmax⟩ := hl.strictify hB hs hf hzD h0 hm
  obtain ⟨h,hh0,hnear⟩ := critical_tilt hB ((chartAt (Vec d) p).map_source hs) hg hlg hg0
  let L := fun r ↦ vary r g h ∘ c
  let P := fun (r : ℝ) (x : ℝ × X) ↦
    x.1 ∈ Ioo (-b) b ∧ x ∉ E ∧ x.2 ∈ (chartAt (Vec d) p).source ∧
    ContDiffAt ℝ 2 (vary r g h) (c x) ∧ LightAt B p (vary r g h) (c x) ∧
    (0 < r → 0 ≤ h (c x) → fderiv ℝ (vary r g h) (c x) ≠ 0)
  have ht' : ∀ᶠ x : ℝ × X in 𝓝 z, x.1 ∈ Ioo (-b) b :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  have hs' : ∀ᶠ x : ℝ × X in 𝓝 z, x.2 ∈ (chartAt (Vec d) p).source :=
    continuous_snd.continuousAt.eventually ((chartAt (Vec d) p).open_source.mem_nhds hs)
  have hh : ∀ᶠ a : ℝ × ℝ × X in 𝓝 (0,z), P a.1 a.2 ∧ ContinuousAt (Function.uncurry L) a := by
    have hcz : ContinuousAt (fun a : ℝ × ℝ × X ↦ c a.2) (0,z) :=
      (coord_regular hs).continuousAt.comp (f := Prod.snd) (x := ((0:ℝ),z)) continuousAt_snd
    have hc' : ContinuousAt (fun a : ℝ × ℝ × X ↦ (a.1,c a.2)) (0,z) :=
      continuousAt_fst.prodMk_nhds hcz
    filter_upwards [continuous_snd.continuousAt.eventually (ht'.and (he.and hs')),
      hc'.eventually hnear] with a hu ha
    obtain ⟨hd,hk,hA,hB'⟩ := ha
    have hc'' : ContinuousAt (fun w : ℝ × ℝ × X ↦ c w.2) a :=
      (coord_regular hu.2.2).continuousAt.comp continuousAt_snd
    refine ⟨⟨hu.1,hu.2.1,hu.2.2,vary_regular hd hk _,hA,hB'⟩,?_⟩
    exact (hd.continuousAt.comp (x := a) (f := fun w ↦ c w.2) hc'').add (continuousAt_fst.mul (hk.continuousAt.comp (x := a) (f := fun w ↦ c w.2) hc''))
  have hm' : ∀ᶠ x in 𝓝 z, x ∈ F → x ≠ z → L 0 x < L 0 z := by
    simpa [L,vary,c] using hmax
  obtain ⟨r,hr,x,hx,⟨htx,hex,hsx,hgx,hLx,hnx⟩,horde,hcomp,hmx⟩ :=
    strict_max_perturb hc hz hm' hh
  have hordering : g (c x) ≤ g (c z) := by simpa [L,vary] using horde
  have hcomp' : g (c z) ≤ g (c x) + r * h (c x) := by
    have hzero : h (c z) = 0 := hh0
    simpa only [L,vary,Function.comp_apply,hzero,mul_zero,add_zero] using hcomp
  have hnn : 0 ≤ h (c x) := nonneg_of_mul_nonneg_right (by linarith only [hordering,hcomp']) hr
  exact hw.no_chart_max hB hx htx hex hsx hgx hLx hmx (hnx hr hnn)

theorem Certificate.no_witness (h : Certificate B b H E) (hB : Admissible B)
    (hH : H ⊆ J b ×ˢ B.D) (hE : IsClosed E)
    (he : ∀ x ∈ E, x.2 ∈ frontier B.D) (hw : Witness B b H E F) : False := by
  obtain ⟨f,hf,hl,ho,h0,hend⟩ := h
  have hF := hw.hidden.trans hH
  have hc := (isCompact_Icc.prod hB.2.1).of_isClosed_subset hw.closed hF
  obtain ⟨w,hwF,ht,hm,_⟩ := hidden_max hc hF hw.middle hf
    (fun y hy ↦ h0 y (hw.hidden hy)) (fun y hy ↦ hend y (hw.hidden hy))
  have hL : LightAt B w.2 (localField w.2 f) (coord w.2 w) :=
    fun v hv ↦ hl w (hw.hidden hwF) v ((gForm_apply _ _ _ _ _).symm.trans hv)
  by_cases hn : fderiv ℝ (localField w.2 f) (coord (d := d) w.2 w) = 0
  · have hne : w ∉ E := by
      intro hwe
      obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 _ (he _ hwe)
      have hneg := ho _ hwe _ hρ
      unfold coord at hn
      dsimp only at hneg
      rw [hn,zero_apply] at hneg
      exact lt_irrefl _ hneg
    exact hw.no_critical_max hB hc hwF (hF hwF) ht (hE.isOpen_compl.mem_nhds hne) hf hL hn hm
  exact hw.no_lit_max hwF ht ((hf.preferred (hF hwF)).of_le (by simp)) hL hm.isLocalMaxOn hn (ho w)

end RobustWave
