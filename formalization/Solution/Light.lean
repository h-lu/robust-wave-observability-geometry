module

public import Solution.Flat
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A certificate has strictly increasing slope along a hidden straight light segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Slope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {f : E → ℝ} {z : ℝ → E} {u : E}

/-- Slopes at the two ends straddle the secant, including when the only
control at an endpoint is smooth extendibility to its neighborhood. -/
theorem light_secant (hab : a < b) (hz : ∀ s, HasDerivAt z u s)
    (hf : ∀ s ∈ Icc a b, ContDiffAt ℝ ∞ f (z s))
    (hpos : ∀ s ∈ Ioo a b, 0 < fderiv ℝ (fun y ↦ fderiv ℝ f y u) (z s) u) :
    fderiv ℝ f (z a) u < (f (z b) - f (z a)) / (b - a) ∧
    (f (z b) - f (z a)) / (b - a) < fderiv ℝ f (z b) u := by
  let D := fun y ↦ fderiv ℝ f y u
  have hd (s : ℝ) (hs : s ∈ Icc a b) : DifferentiableAt ℝ D (z s) :=
    ((hf s hs).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      |>.clm_apply (differentiableAt_const _)
  have h' (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt (f ∘ z) ((D ∘ z) s) s :=
    ((hf s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hz s)
  have hm : StrictMonoOn (D ∘ z) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun s hs ↦ ((hd s hs).continuousAt.comp (hz s).continuousAt).continuousWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [((hd s (Ioo_subset_Icc_self hs)).hasFDerivAt.comp_hasDerivAt s (hz s)).deriv]
      exact hpos s hs
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (f ∘ z) (D ∘ z) hab
    (fun t ht ↦ (h' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ h' t (Ioo_subset_Icc_self ht))
  exact ⟨(hm (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hs) hs.1).trans_eq he,
    he ▸ hm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hab.le) hs.2⟩

end Slope

variable {d : ℕ} {Ω : Set (Vec d)} {b : ℝ} {f : ℝ × Vec d → ℝ}

/-- The light Hessian test in Euclidean coordinates. -/
def Light (f : ℝ × Vec d → ℝ) (z : ℝ × Vec d) : Prop :=
  ∀ v : Vec d, ‖v‖ = 1 →
    0 < fderiv ℝ (fun a ↦ fderiv ℝ f a (1,v)) z (1,v)

theorem flat_certificate_iff {H F : Set (ℝ × Vec d)} :
    Certificate (flat Ω) b H F ↔
    ∃ f, Smooth (flat Ω) b f ∧ (∀ z ∈ H, Light f z) ∧
      (∀ z ∈ F, OutNegative (flat Ω) f z.1 z.2) ∧
      (∀ z ∈ H, z.1 = 0 → 0 < f z) ∧
      (∀ z ∈ H, z.1 = -b ∨ z.1 = b → f z < 0) := by
  have hunit (v : Vec d) : ‖v‖ ^ 2 = 1 ↔ ‖v‖ = 1 := by
    constructor
    · intro h
      nlinarith [norm_nonneg v]
    · intro h; rw [h, one_pow]
  simp only [Certificate, Light, flat_speed, hunit, flat_hess]
  rfl

theorem Smooth.at_flat (h : Smooth (flat Ω) b f)
    {z} (hz : z ∈ J b ×ˢ closure Ω) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨U, ho, hu, hf⟩ := flat_smooth.mp h
  exact hf.contDiffAt (ho.mem_nhds (hu hz))

theorem line_velocity (p v : Vec d) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t,p + t • v)) (1,v) s := by
  simpa using (hasDerivAt_id' s).prodMk (((hasDerivAt_id' s).smul_const v).const_add p)

/-- A hidden segment from the middle to each time face forces the
spatial derivative at its vertex to be strictly negative. -/
theorem light_vertex (hb : 0 < b) {p v : Vec d} (hv : ‖v‖ = 1)
    (h : ∀ t ∈ J b, let z := (t,p + |t| • v)
      ContDiffAt ℝ ∞ f z ∧ Light f z ∧
      (t = 0 → 0 < f z) ∧ (t = -b ∨ t = b → f z < 0)) :
    fderiv ℝ f (0,p) (0,v) < 0 := by
  have hzero : 0 < f (0,p) := by
    simpa using (h 0 ⟨neg_nonpos.mpr hb.le, hb.le⟩).2.2.1 rfl
  have hplus : f (b,p + b • v) < 0 := by
    simpa [abs_of_pos hb] using
      (h b ⟨by linarith, le_rfl⟩).2.2.2 (Or.inr rfl)
  have hminus : f (-b,p + b • v) < 0 := by
    simpa [abs_of_pos hb] using
      (h (-b) ⟨le_rfl, by linarith⟩).2.2.2 (Or.inl rfl)
  have hforward (t : ℝ) (ht : t ∈ Icc 0 b) :
      ContDiffAt ℝ ∞ f (t,p + t • v) ∧ Light f (t,p + t • v) := by
    have hh := h t ⟨le_trans (neg_nonpos.mpr hb.le) ht.1, ht.2⟩
    simpa only [abs_of_nonneg ht.1] using And.intro hh.1 hh.2.1
  have hback (t : ℝ) (ht : t ∈ Icc (-b) 0) :
      ContDiffAt ℝ ∞ f (t,p + t • (-v)) ∧ Light f (t,p + t • (-v)) := by
    have hh := h t ⟨ht.1, ht.2.trans hb.le⟩
    simpa only [abs_of_nonpos ht.2, neg_smul, smul_neg] using And.intro hh.1 hh.2.1
  have h1 := (light_secant (f := f) hb (line_velocity p v)
    (fun t ht ↦ (hforward t ht).1) (fun t ht ↦
      (hforward t (Ioo_subset_Icc_self ht)).2 v hv)).1
  have h2 := (light_secant (f := f) (neg_neg_of_pos hb) (line_velocity p (-v))
    (fun t ht ↦ (hback t ht).1) (fun t ht ↦
      (hback t (Ioo_subset_Icc_self ht)).2 (-v) (by simpa using hv))).2
  simp only [zero_smul, add_zero, sub_zero, neg_smul, smul_neg, neg_neg, neg_zero, zero_sub] at h1 h2
  have hp := h1.trans (div_neg_of_neg_of_pos (sub_neg.mpr (hplus.trans hzero)) hb)
  have hm := (div_pos (sub_pos.mpr (hminus.trans hzero)) hb).trans h2
  have he : ((1 : ℝ),v) - (1,-v) = (0,v) + (0,v) := by ext <;> simp
  have hd := congrArg (fderiv ℝ f (0,p)) he
  rw [map_sub, map_add] at hd
  linarith

theorem time_shift {t : ℝ} (ht : t ∈ Ioo (-b) b) :
    ∀ᶠ s in 𝓝 (0 : ℝ), t+s ∈ J b := by
  have hc : ContinuousAt (fun s : ℝ ↦ t+s) 0 := by fun_prop
  exact (hc.eventually (Ioo_mem_nhds (by simpa using ht.1)
    (by simpa using ht.2) : Ioo (-b) b ∈ 𝓝 (t + 0))).mono fun _ hs ↦ Ioo_subset_Icc_self hs

end RobustWave
