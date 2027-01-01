module

public import Solution.UnitDirections

/-! Noncritical maximum tests in a fixed spatial patch. -/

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

/-- The Hessian inequality in one spatial chart. -/
def LightAt (B : Body d X) (p : X) (g : ℝ × Vec d → ℝ) (z : ℝ × Vec d) : Prop :=
  ∀ v, gForm B p z.2 v v = 1 → 0 < hess B p g z (1,v) (1,v)

variable {g : ℝ × Vec d → ℝ} {f : ℝ × X → ℝ} {z : ℝ × X}

omit [MeasurableSpace X] in
theorem coord_germ {w : ℝ × Vec d} (hw : w.2 ∈ (chartAt (Vec d) p).target)
    (g : ℝ × Vec d → ℝ) :
    localField p (g ∘ coord p) =ᶠ[𝓝 w] g := by
  have hh : ∀ᶠ a : ℝ × Vec d in 𝓝 w, a.2 ∈ (chartAt (Vec d) p).target :=
    continuous_snd.continuousAt.eventually ((chartAt (Vec d) p).open_target.mem_nhds hw)
  filter_upwards [hh] with a ha
  simp only [localField,Function.comp_apply,coord,(chartAt (Vec d) p).right_inv ha]

omit [MeasurableSpace X] in
theorem decode_germ (hz : z.2 ∈ (chartAt (Vec d) p).source) (f : ℝ × X → ℝ) :
    localField (d := d) p f ∘ coord p =ᶠ[𝓝 z] f := by
  have hh : ∀ᶠ a : ℝ × X in 𝓝 z, a.2 ∈ (chartAt (Vec d) p).source :=
    continuous_snd.continuousAt.eventually ((chartAt (Vec d) p).open_source.mem_nhds hz)
  filter_upwards [hh] with a ha
  simp only [localField,Function.comp_apply,coord,(chartAt (Vec d) p).left_inv ha]

variable [IsManifold (Iₑ d) ∞ X]

theorem LightAt.preferred (h : LightAt B p (localField p f) (coord p z))
    (hB : Admissible B) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (hf : ContDiffAt ℝ 2 (localField p f) (coord (d := d) p z)) :
    LightAt B z.2 (localField z.2 f) (coord z.2 z) := by
  have hs := changeChart_source hz
  have hh : ContDiffAt ℝ 2 (localField p f)
      (z.1,changeChart z.2 p (chartAt (Vec d) z.2 z.2)) := by
    rw [changeChart_center]
    exact hf
  intro v hv
  have he := hB.hess_change hs hh (1,v) (1,v)
  have hk := form_change B hs v v
  rw [changeChart_center] at he hk
  exact (h _ (hk.symm.trans hv)).trans_eq he.symm

omit [MeasurableSpace X] in
theorem noncritical_preferred (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (hf : ContDiffAt ℝ 2 (localField p f) (coord (d := d) p z))
    (hn : fderiv ℝ (localField p f) (coord (d := d) p z) ≠ 0) :
    fderiv ℝ (localField z.2 f) (coord (d := d) z.2 z) ≠ 0 := by
  have hs := changeChart_source hz
  have hh : ContDiffAt ℝ 2 (localField p f)
      (z.1,changeChart z.2 p (chartAt (Vec d) z.2 z.2)) := by
    rw [changeChart_center]
    exact hf
  intro he
  apply hn
  apply ContinuousLinearMap.ext
  rintro ⟨s,w⟩
  obtain ⟨v,hv⟩ := (changeChart_bijective hs).2 w
  have hk := localField_change_deriv hs hh (s,v)
  rw [changeChart_center] at hk
  dsimp only at hk
  rw [hv] at hk
  exact hk.symm.trans (DFunLike.congr_fun he _)

omit [IsManifold (Iₑ d) ∞ X] in
theorem Witness.no_lit_max (hw : Witness B b H E F) (hz : z ∈ F)
    (ht : z.1 ∈ Ioo (-b) b) (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z))
    (hl : LightAt B z.2 (localField z.2 f) (coord z.2 z))
    (hm : IsLocalMaxOn f F z) (hn : fderiv ℝ (localField z.2 f) (coord (d := d) z.2 z) ≠ 0)
    (ho : z ∈ E → OutNegative B f z.1 z.2) : False := by
  obtain ⟨v,hv,_,hess⟩ := hw.test _ hz ht f hf hm hn ho
  exact (hl v ((gForm_apply _ _ _ _ _).trans hv)).not_ge hess

theorem Witness.no_chart_max (hw : Witness B b H E F) (hB : Admissible B)
    (hz : z ∈ F) (ht : z.1 ∈ Ioo (-b) b) (he : z ∉ E)
    (hs : z.2 ∈ (chartAt (Vec d) p).source)
    (hf : ContDiffAt ℝ 2 g (coord p z)) (hl : LightAt B p g (coord p z))
    (hm : IsLocalMaxOn (g ∘ coord p) F z) (hn : fderiv ℝ g (coord p z) ≠ 0) :
    False := by
  have h := coord_germ (w := coord (d := d) p z) ((chartAt (Vec d) p).map_source hs) g
  have hc := hf.congr_of_eventuallyEq h
  have hc' : ContDiffAt ℝ 2 (localField p (g ∘ coord p))
      (z.1,changeChart z.2 p (chartAt (Vec d) z.2 z.2)) := by
    rw [changeChart_center]
    exact hc
  have hL : LightAt B p (localField p (g ∘ coord p)) (coord p z) :=
    fun v hv ↦ (hl v hv).trans_eq (hess_congr h _ _ _ _).symm
  refine hw.no_lit_max hz ht (localField_change_regular (changeChart_source hs) hc')
    (hL.preferred hB hs hc) hm (noncritical_preferred hs hc ?_) (fun h ↦ False.elim (he h))
  rwa [h.fderiv_eq]

end RobustWave
