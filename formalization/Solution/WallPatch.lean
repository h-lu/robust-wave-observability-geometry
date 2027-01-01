module

public import Solution.Cutoff

/-! Local smooth functions with the prescribed outward sign, including at time faces. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

omit [T2Space X] in
theorem wallTest_inward (hB : Admissible B) (hp : p ∈ frontier B.D)
    (hρ : DefinesWall B p ρ) (t : ℝ) :
    Inward B (-wallTest p ρ) (t,p) := by
  let y := chartAt (Vec d) p p
  let u : ℝ × Vec d → ℝ := fun a ↦ -ρ a.2
  have he : localField p (-wallTest p ρ) =ᶠ[𝓝 (t,y)] u :=
    (wallTest_local p ρ t).mono fun _ h ↦ congrArg Neg.neg h
  have hd : ContDiffAt ℝ 2 u (t,y) :=
    (hρ.1.comp contDiff_snd).neg.contDiffAt.of_le (by simp)
  apply (hρ.sign_near hB).self_of_nhds hp t _ (hd.congr_of_eventuallyEq he)
  change fderiv ℝ (localField p (-wallTest p ρ)) (t,y)
      (0,sharp B p y (fderiv ℝ ρ y)) < 0
  rw [he.fderiv_eq]
  have hd' := (hρ.1.differentiable (by simp) y).hasFDerivAt
  rw [show u = -(ρ ∘ (Prod.snd : ℝ × Vec d → Vec d)) from rfl,
    (hd'.comp (t,y) hasFDerivAt_snd).neg.fderiv,neg_apply,neg_lt_zero]
  exact sharp_pos B (mem_chart_target _ _) hρ.2.2.1

omit [T2Space X] in
theorem wallTest_reg (hρ : DefinesWall B p ρ) (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ (-wallTest p ρ) z :=
  coord_regular_comp (g := fun a ↦ -ρ a.2) hz (hρ.1.comp contDiff_snd).neg.contDiffAt

omit [T2Space X] [MeasurableSpace X] in
theorem smooth_preferred (h : ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ f z) :
    ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z) := by
  refine (local_regular (mem_chart_target _ _) ?_).of_le (by simp)
  simpa [decode,coord] using h

omit [T2Space X] in
theorem normalValue_mul_zero (B : Body d X) (ρ : Vec d → ℝ)
    (hf : ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ f z)
    (hg : ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ g z) (hz : g z = 0) :
    normalValue B z.2 ρ (fun x ↦ f x * g x) z = f z * normalValue B z.2 ρ g z := by
  let a := coord (d := d) z.2 z
  let F := localField (d := d) z.2 f
  let G := localField (d := d) z.2 g
  let v := ((0:ℝ),sharp B z.2 a.2 (fderiv ℝ ρ a.2))
  have hf' : DifferentiableAt ℝ F a := (smooth_preferred hf).differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ G a := (smooth_preferred hg).differentiableAt (by norm_num)
  have ha : F a = f z := local_center z.2 f z.1
  have hb : G a = 0 := (local_center z.2 g z.1).trans hz
  change fderiv ℝ (F * G) a v = f z * fderiv ℝ G a v
  rw [(hf'.hasFDerivAt.mul hg'.hasFDerivAt).fderiv,ha,hb]
  simp

omit [T2Space X] in
theorem normalValue_zero (B : Body d X) (ρ : Vec d → ℝ) (he : f =ᶠ[𝓝 z] 0) :
    normalValue B z.2 ρ f z = 0 := by
  have he' : localField z.2 f =ᶠ[𝓝 (coord (d := d) z.2 z)] 0 :=
    localField_germ he
  unfold coord at he'
  dsimp only [normalValue]
  rw [he'.fderiv_eq]
  simp

theorem PairData.wall_patch (D : PairData B b H E) (hz : z ∈ E) :
    ∃ f : ℝ × X → ℝ, Smooth B b f ∧
      (∀ x ∈ E, ∀ σ, DefinesWall B x.2 σ → normalValue B x.2 σ f x ≤ 0) ∧ Inward B f z := by
  have hp := D.wall z hz
  obtain ⟨ρ,hρ⟩ := D.body.2.2.2.2.2.1 _ hp
  let S := -wallTest z.2 ρ
  have hi : OutNegative B S z.1 z.2 := wallTest_inward D.body hp hρ z.1
  have hS : ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ S z := wallTest_reg hρ (mem_chart_source _ _)
  have hh : ∀ᶠ x in 𝓝 z, ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ S x ∧
      (x ∈ E → S x = 0 ∧ Inward B S x) := by
    filter_upwards [continuous_snd.continuousAt.eventually (hρ.near D.body),
      hi.near D.body hp (smooth_preferred hS)] with x hx hin
    refine ⟨wallTest_reg hρ hx.1,fun h ↦ ⟨?_,hin (D.wall x h)⟩⟩
    exact neg_eq_zero.mpr (hx.2.2.2 (D.wall x h))
  obtain ⟨χ,hχ⟩ := bump_at (d := d) hh
  let g := fun x ↦ χ x * S x
  have hlo : S =ᶠ[𝓝 z] g := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x = 1 at hx
    simp [g,hx]
  have hIn : Inward B S z := hi
  refine ⟨g,smooth_of_global _ _ (bump_cut χ (fun x hx ↦ (hχ x hx).1)),?_,hIn.congr hlo⟩
  intro x hx σ hσ
  by_cases h : x ∈ tsupport χ
  · obtain ⟨hs,hh'⟩ := hχ x h
    obtain ⟨h0,hN⟩ := hh' hx
    exact (normalValue_mul_zero B σ χ.contMDiffAt hs h0).trans_le
      (mul_nonpos_of_nonneg_of_nonpos χ.nonneg (hN σ hσ).le)
  · have h0 : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with w hw
      simp [g,hw]
    exact (normalValue_zero B σ h0).le

/-- Compact gluing gives the needed wall correction without requiring a
global signed distance or any nonempty part of the wall. -/
theorem PairData.wall_correction (D : PairData B b H E) :
    ∃ f : ℝ × X → ℝ, Smooth B b f ∧ ∀ z ∈ E, Inward B f z := by
  let P := fun A ↦ ∃ f : ℝ × X → ℝ, Smooth B b f ∧
      (∀ x ∈ E, ∀ σ, DefinesWall B x.2 σ → normalValue B x.2 σ f x ≤ 0) ∧
      A ⊆ E ∧ ∀ z ∈ A, Inward B f z
  suffices P E by
    obtain ⟨u,hu,_,_,hh⟩ := this
    exact ⟨u,hu,hh⟩
  apply D.wallCompact.induction_on (p := P)
  · exact ⟨0,smooth_const _ _ _,fun x _ σ _ ↦ (normalValue_zero B σ .rfl).le,
      empty_subset _,by simp⟩
  · rintro A A' h ⟨u,hu,hw,hs,hh⟩
    exact ⟨u,hu,hw,h.trans hs,fun x hx ↦ hh x (h hx)⟩
  · rintro A A' ⟨u,hu,hw,hs,hh⟩ ⟨v,hv,hv',hs',hh'⟩
    have he (x : ℝ × X) (hx : x ∈ E) (σ : Vec d → ℝ) :
        normalValue B x.2 σ (vary 1 u v) x =
          normalValue B x.2 σ u x + normalValue B x.2 σ v x := by
      rw [normalValue_vary B σ ((hu.preferred (D.inside (D.sub hx))).of_le (by simp))
        ((hv.preferred (D.inside (D.sub hx))).of_le (by simp)),one_mul]
    refine ⟨_,hu.vary hv 1,fun x hx σ hd ↦ (he x hx σ).trans_le
      (add_nonpos (hw x hx σ hd) (hv' x hx σ hd)),union_subset hs hs',?_⟩
    rintro x (hx | hx) σ hd
    · exact (he x (hs hx) σ).trans_lt
        (add_neg_of_neg_of_nonpos (hh x hx σ hd) (hv' x (hs hx) σ hd))
    · exact (he x (hs' hx) σ).trans_lt
        (add_neg_of_nonpos_of_neg (hw x (hs' hx) σ hd) (hh' x hx σ hd))
  · intro x hx
    obtain ⟨u,hu,hw,hh⟩ := D.wall_patch hx
    have hN : OutNegative B u x.1 x.2 := hh
    have hg := hN.near D.body (D.wall x hx)
      ((hu.preferred (D.inside (D.sub hx))).of_le (by simp))
    refine ⟨E ∩ {z | Inward B u z},?_,u,hu,hw,inter_subset_left,fun _ h ↦ h.2⟩
    filter_upwards [self_mem_nhdsWithin,hg.filter_mono nhdsWithin_le_nhds] with y hy hh'
    exact ⟨hy,hh' (D.wall y hy)⟩

end RobustWave
