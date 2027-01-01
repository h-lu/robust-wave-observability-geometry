module

public import Solution.OpenSigns
public import Solution.Maximum

/-! The cone of nonnegative smooth functions used in Step 2 of Proposition 2.2. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

/-- General pairs of compact sets in Definition 2.1. -/
structure PairData (B : Body d X) (b : ℝ) (H E : Set (ℝ × X)) : Prop where
  body : Admissible B
  compact : IsCompact H
  inside : H ⊆ J b ×ˢ B.D
  wallCompact : IsCompact E
  sub : E ⊆ H
  wall : ∀ z ∈ E, z.2 ∈ frontier B.D

/-- The cone with zero time faces. The differential conditions are required
only at positive values. In particular, the zero function belongs. -/
structure Cone (B : Body d X) (b : ℝ) (H E : Set (ℝ × X)) (f : ℝ × X → ℝ) : Prop where
  reg : Smooth B b f
  nonneg : ∀ z, 0 ≤ f z
  faces : ∀ z ∈ H, z.1 = -b ∨ z.1 = b → f z = 0
  light : ∀ z ∈ H, 0 < f z → Lit B f z
  inward : ∀ z ∈ E, 0 < f z → Inward B f z

/-- Common zero set on the hidden region. -/
def nucleus (B : Body d X) (b : ℝ) (H E : Set (ℝ × X)) :=
  {z | z ∈ H ∧ ∀ f, Cone B b H E f → f z = 0}

theorem smooth_const (B : Body d X) (b c : ℝ) :
    Smooth B b (fun _ ↦ c) :=
  ⟨univ,isOpen_univ,subset_univ _,contMDiffOn_const⟩

theorem Cone.zero (B : Body d X) (b : ℝ) (H E : Set (ℝ × X)) :
    Cone B b H E 0 :=
  ⟨smooth_const _ _ _,fun _ ↦ le_rfl,fun _ _ _ ↦ rfl,
    fun _ _ h ↦ False.elim ((lt_irrefl (0:ℝ)) h),
    fun _ _ h ↦ False.elim ((lt_irrefl (0:ℝ)) h)⟩

omit [MeasurableSpace X] in
theorem nonneg_critical (h : ∀ z, 0 ≤ f z) (hz : f z = 0) :
    fderiv ℝ (localField z.2 f) (coord (d := d) z.2 z) = 0 := by
  have h0 : localField z.2 f (coord (d := d) z.2 z) = 0 :=
    (decode_germ (p := z.2) (d := d) (z := z) (mem_chart_source _ _) f).eq_of_nhds.trans hz
  have hm : IsLocalMin (localField z.2 f) (coord (d := d) z.2 z) :=
    .of_forall fun w ↦ h0.trans_le (h (decode z.2 w))
  exact hm.fderiv_eq_zero

theorem nonneg_hess (B : Body d X) (h : ∀ z, 0 ≤ f z) (hz : f z = 0)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z)) (v : ℝ × Vec d) :
    0 ≤ hess B z.2 (localField z.2 f) (coord z.2 z) v v := by
  let w := coord (d := d) z.2 z
  let g := localField (d := d) z.2 f
  have h0 : g w = 0 := (decode_germ (p := z.2) (d := d) (z := z)
    (mem_chart_source _ _) f).eq_of_nhds.trans hz
  have hm : IsLocalMaxOn (-g) univ w :=
    .of_forall fun a ↦ neg_le_neg (h0.trans_le (h (decode z.2 a)))
  have hn := (line_max (v := v) hm hf.neg (.of_forall fun _ ↦ mem_univ _)).2
  have he : (fun a ↦ fderiv ℝ (-g) a v) =ᶠ[𝓝 w] -(fun a ↦ fderiv ℝ g a v) := by
    filter_upwards [hf.eventually (by simp)] with a ha
    exact DFunLike.congr_fun (ha.differentiableAt (by norm_num)).hasFDerivAt.neg.fderiv v
  rw [he.fderiv_eq,(c2_direction hf v).neg.fderiv,neg_apply,neg_nonpos] at hn
  rw [hess,nonneg_critical h hz,zero_apply,sub_zero,(c2_direction hf v).fderiv]
  exact hn

theorem Cone.normal_nonpos (h : Cone B b H E f) (he : z ∈ E)
    (hρ : DefinesWall B z.2 ρ) : normalValue B z.2 ρ f z ≤ 0 := by
  rcases (h.nonneg z).eq_or_lt with h0 | hp
  · unfold normalValue
    exact (DFunLike.congr_fun (nonneg_critical (d := d) h.nonneg h0.symm) _).le
  exact (h.inward z he hp ρ hρ).le

variable [IsManifold (Iₑ d) ∞ X]

theorem Cone.hess_nonneg (h : Cone B b H E f) (D : PairData B b H E) (hh : z ∈ H)
    {v : Vec d} (hv : gForm B z.2 (chartAt (Vec d) z.2 z.2) v v = 1) :
    0 ≤ hess B z.2 (localField z.2 f) (coord z.2 z) (1,v) (1,v) := by
  rcases (h.nonneg z).eq_or_lt with h0 | hp
  · exact nonneg_hess B h.nonneg h0.symm ((h.reg.preferred (D.inside hh)).of_le (by simp)) _
  exact (h.light z hh hp v hv).le

/-- The second term may fail to have the signs where the combined function
already has them. This is used on the annulus of the cutoff. -/
theorem Cone.combine (hf : Cone B b H E f) (D : PairData B b H E) (hg : Smooth B b g)
    (hn : ∀ z, 0 ≤ g z) (he : ∀ z ∈ H, z.1 = -b ∨ z.1 = b → g z = 0)
    {r : ℝ} (hr : 0 < r)
    (hl : ∀ z ∈ H, 0 < g z → Lit B g z ∨ Lit B (vary r f g) z)
    (ho : ∀ z ∈ E, 0 < g z → Inward B g z ∨ Inward B (vary r f g) z) :
    Cone B b H E (vary r f g) := by
  refine ⟨hf.reg.vary hg r,fun z ↦ add_nonneg (hf.nonneg z) (mul_nonneg hr.le (hn z)),?_,?_,?_⟩
  · intro z hz hs
    simp [vary,hf.faces z hz hs,he z hz hs]
  · intro z hz hpos v hv
    have h1 := (hf.reg.preferred (D.inside hz)).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
    have h2 := (hg.preferred (D.inside hz)).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
    have hv' := vary_hess B z.2 h1 h2 r (1,v) (1,v)
    refine lt_of_lt_of_eq ?_ hv'.symm
    rcases (hn z).eq_or_lt with h0 | hp
    · have h : 0 < f z := by simpa only [vary,← h0,mul_zero,add_zero] using hpos
      exact add_pos_of_pos_of_nonneg (hf.light z hz h v hv)
        (mul_nonneg hr.le (nonneg_hess B hn h0.symm h2 _))
    rcases hl z hz hp with h | h
    · exact add_pos_of_nonneg_of_pos (hf.hess_nonneg D hz hv) (mul_pos hr (h v hv))
    exact (h v hv).trans_eq hv'
  · intro z hz hpos
    apply (inward_iff _ _ _).mpr
    intro ρ hρ
    have h1 := (hf.reg.preferred (D.inside (D.sub hz))).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
    have h2 := (hg.preferred (D.inside (D.sub hz))).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
    rw [normalValue_vary B ρ h1 h2]
    rcases (hn z).eq_or_lt with h0 | hp
    · have h : 0 < f z := by simpa only [vary,← h0,mul_zero,add_zero] using hpos
      have hx : normalValue B z.2 ρ g z = 0 :=
        DFunLike.congr_fun (nonneg_critical (d := d) hn h0.symm) _
      rw [hx,mul_zero,add_zero]
      exact hf.inward z hz h ρ hρ
    rcases ho z hz hp with h | h
    · exact add_neg_of_nonpos_of_neg (hf.normal_nonpos hz hρ) (mul_neg_of_pos_of_neg hr (h ρ hρ))
    rw [← normalValue_vary B ρ h1 h2]
    exact h ρ hρ

theorem Cone.add (hf : Cone B b H E f) (hg : Cone B b H E g) (D : PairData B b H E) :
    Cone B b H E (f + g) := by
  have he : vary 1 f g = f + g := by ext; simp [vary]
  rw [← he]
  exact hf.combine D hg.reg hg.nonneg hg.faces one_pos (fun z hz hp ↦ .inl (hg.light z hz hp))
    (fun z hz hp ↦ .inl (hg.inward z hz hp))

end RobustWave
