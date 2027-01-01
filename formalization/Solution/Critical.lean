module

public import Solution.StrictMaximum

/-! The critical-point perturbation in the mutual exclusion argument of Proposition 2.2. -/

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

/-- A smooth positive quadratic, using the product coordinates. -/
def penalty (z a : ℝ × Vec d) := (a.1 - z.1)^2 + ‖a.2 - z.2‖ ^ 2

theorem penalty_smooth (z : ℝ × Vec d) : ContDiff ℝ ∞ (penalty z) :=
  ((contDiff_fst.sub contDiff_const).pow 2).add
    (ContDiff.norm_sq ℝ (contDiff_snd.sub contDiff_const))

theorem penalty_pos {z a : ℝ × Vec d} (ha : a ≠ z) : 0 < penalty z a := by
  rcases eq_or_ne a.1 z.1 with he | he
  · have h : a.2 ≠ z.2 := fun h ↦ ha (Prod.ext he h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg _)

theorem penalty_critical (z : ℝ × Vec d) : fderiv ℝ (penalty z) z = 0 := by
  have h : IsLocalMin (penalty z) z :=
    .of_forall fun x ↦ by
      simp only [penalty,sub_self,norm_zero]
      exact (by nlinarith [sq_nonneg (x.1-z.1),sq_nonneg ‖x.2-z.2‖])
  exact h.fderiv_eq_zero

variable [IsManifold (Iₑ d) ∞ X] {f : ℝ × X → ℝ} {z : ℝ × X}

theorem LightAt.strictify (hB : Admissible B) (hs : z.2 ∈ (chartAt (Vec d) p).source)
    (hf : Smooth B b f) (hz : z ∈ J b ×ˢ B.D)
    (hl : LightAt B p (localField p f) (coord p z))
    (h0 : fderiv ℝ (localField p f) (coord (d := d) p z) = 0)
    (hm : IsMaxOn f F z) :
    ∃ g : ℝ × Vec d → ℝ,
      ContDiffAt ℝ ∞ g (coord p z) ∧ LightAt B p g (coord p z) ∧
      fderiv ℝ g (coord p z) = 0 ∧
      ∀ᶠ x in 𝓝 z, x ∈ F → x ≠ z → g (coord p x) < g (coord p z) := by
  let w := coord (d := d) p z
  have hc := hf.local_regular hz hs
  have hp := penalty_smooth w
  have hvar := hl.vary_near hB ((chartAt (Vec d) p).map_source hs) (hc.of_le (by simp))
    (hp.contDiffAt.of_le (by simp))
  have hcont : ContinuousAt (fun r : ℝ ↦ (r,w)) 0 := continuousAt_id.prodMk_nhds continuousAt_const
  have hneg : ∀ᶠ r in 𝓝[<] (0:ℝ), r < 0 := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hneg.and ((hcont.eventually hvar).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨vary r (localField p f) (penalty w), vary_regular hc hp.contDiffAt r,hr',?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [vary_diff (hc.differentiableAt (by simp)) (hp.differentiable (by simp) _) r v,
      h0,penalty_critical]
    simp
  · have hu : ∀ᶠ x : ℝ × X in 𝓝 z, x.2 ∈ (chartAt (Vec d) p).source :=
      continuous_snd.continuousAt.eventually ((chartAt (Vec d) p).open_source.mem_nhds hs)
    filter_upwards [hu] with x hx
    intro hF hn
    have hneq : coord (d := d) p x ≠ w := by
      intro he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact hn (Prod.ext h₁ ((chartAt (Vec d) p).injOn hx hs h₂))
    have hh := mul_neg_of_neg_of_pos hr (penalty_pos hneq)
    have ha : localField p f (coord (d := d) p x) = f x := (decode_germ hx f).eq_of_nhds
    have hb : localField p f (coord (d := d) p z) = f z := (decode_germ hs f).eq_of_nhds
    have hw : penalty w (coord p z) = 0 := by simp [w,penalty]
    rw [vary,vary,ha,hb,hw,mul_zero,add_zero]
    exact (add_lt_of_neg_right _ hh).trans_le (hm hF)

/-- D_u g is a smooth local variation. At a critical point of g+rD_u g,
its value is -r D²g[u,u]. This sign is what is needed at a maximum. -/
theorem critical_tilt {g : ℝ × Vec d → ℝ} {w : ℝ × Vec d}
    (hB : Admissible B) (hs : w.2 ∈ (chartAt (Vec d) p).target)
    (hg : ContDiffAt ℝ ∞ g w) (hl : LightAt B p g w) (h0 : fderiv ℝ g w = 0) :
    ∃ h : ℝ × Vec d → ℝ, h w = 0 ∧
      ∀ᶠ a : ℝ × ℝ × Vec d in 𝓝 (0,w),
        ContDiffAt ℝ 2 g a.2 ∧ ContDiffAt ℝ 2 h a.2 ∧ LightAt B p (vary a.1 g h) a.2 ∧
        (0 < a.1 → 0 ≤ h a.2 → fderiv ℝ (vary a.1 g h) a.2 ≠ 0) := by
  obtain ⟨v,hv⟩ := exists_unit B hs (by have := hB.1; omega)
  let u := ((1:ℝ),v)
  let h := fun x ↦ fderiv ℝ g x u
  have hh : ContDiffAt ℝ 2 h w :=
    (hg.fderiv_right (m := 2) (by simp)).clm_apply contDiffAt_const
  have hp : 0 < fderiv ℝ h w u := by
    have hpos := hl v hv
    rwa [hess,h0,zero_apply,sub_zero] at hpos
  have h2 : ContDiffAt ℝ 2 g w := hg.of_le (by simp)
  have hnear : ∀ᶠ x in 𝓝 w, 0 < fderiv ℝ h x u :=
    ((hh.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).eventually (lt_mem_nhds hp)
  refine ⟨h,by simp [h,h0],?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually (h2.eventually (by simp)),
    continuous_snd.continuousAt.eventually (hh.eventually (by simp)),
    hl.vary_near hB hs h2 hh,continuous_snd.continuousAt.eventually hnear] with a ha hb hc hd
  refine ⟨ha,hb,hc,?_⟩
  intro hr hn he
  have hv := DFunLike.congr_fun he u
  rw [vary_diff (ha.differentiableAt (by norm_num)) (hb.differentiableAt (by norm_num)),
    zero_apply] at hv
  exact (add_pos_of_nonneg_of_pos hn (mul_pos hr hd)).ne' hv

end RobustWave
