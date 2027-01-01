module

public import Solution.CauchyData

/-! Smooth forced real scalar equations with arbitrary data at one time, including the zero frequency. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {f c s : ℝ → ℝ} {k : ℝ}

theorem smooth_primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ t, HasDerivAt f (g t) t) : ContDiff ℝ ∞ f :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (h t).differentiableAt,by
    rwa [show deriv f = g from funext fun t ↦ (h t).deriv]⟩

def timePrim (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ r in a..t, f r

theorem timePrim_deriv (hf : ContDiff ℝ ∞ f) (a t : ℝ) :
    HasDerivAt (timePrim a f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
    hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt

structure FundamentalPair (a k : ℝ) (c s : ℝ → ℝ) : Prop where
  regc : ContDiff ℝ ∞ c
  regs : ContDiff ℝ ∞ s
  initc : c a = 1
  inits : s a = 0
  dc : ∀ t, HasDerivAt c ((1-k)*s t) t
  ds : ∀ t, HasDerivAt s (c t) t
  identity : ∀ t, c t^2 - (1-k)*s t^2 = 1

theorem fundamental_pair (a : ℝ) (hk : 1 ≤ k) : ∃ c s, FundamentalPair a k c s := by
  rcases hk.eq_or_lt with rfl|hp
  · refine ⟨fun _ ↦ 1,fun t ↦ t-a,contDiff_const,contDiff_id.sub contDiff_const,rfl,
      sub_self _,fun t ↦ ?_,fun t ↦ ?_,fun t ↦ by simp⟩
    · simp only [sub_self,zero_mul]
      exact hasDerivAt_const t 1
    exact (hasDerivAt_id' t).sub_const a
  let u := Real.sqrt (k-1)
  have hu : 0 < u := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have he : 1-k = -u^2 := by rw [show u^2 = _ from Real.sq_sqrt (sub_pos.mpr hp).le]; ring
  let z t := u * (t-a)
  have hz : ContDiff ℝ ∞ z := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hd (t) : HasDerivAt z u t := by
    simpa using ((hasDerivAt_id' t).sub_const a).const_mul u
  refine ⟨fun t ↦ Real.cos (z t),fun t ↦ Real.sin (z t) / u,hz.cos,hz.sin.div_const u,
    by simp [z],by simp [z],fun t ↦ ?_,fun t ↦ ?_,fun t ↦ ?_⟩
  · convert! (hd t).cos using 1
    rw [he]
    field_simp
  · convert! (hd t).sin.div_const u using 1
    field_simp
  · rw [he,div_pow]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (z t)]

theorem mode_ivp (a : ℝ) (hk : 1 ≤ k) (hf : ContDiff ℝ ∞ f) (y p : ℝ) :
    ∃ x, ContDiff ℝ ∞ x ∧ x a = y ∧ deriv x a = p ∧
      ∀ t, (1-k)*x t - deriv (deriv x) t = f t := by
  obtain ⟨c,s,h⟩ := fundamental_pair a hk
  let Y t := y + timePrim a (s*f) t
  let P t := p - timePrim a (c*f) t
  let x t := c t * Y t + s t * P t
  let v t := (1-k)*s t * Y t + c t * P t
  have hy (t) : HasDerivAt Y (s t * f t) t := (timePrim_deriv (h.regs.mul hf) a t).const_add y
  have hp (t) : HasDerivAt P (-(c t * f t)) t := (timePrim_deriv (h.regc.mul hf) a t).const_sub p
  have dx (t) : HasDerivAt x (v t) t := by
    convert! ((h.dc t).fun_mul (hy t)).fun_add ((h.ds t).fun_mul (hp t)) using 1
    unfold v
    ring
  have dv (t) : HasDerivAt v ((1-k)*x t - f t) t := by
    convert! (((h.ds t).const_mul (1-k)).fun_mul (hy t)).fun_add
      ((h.dc t).fun_mul (hp t)) using 1
    unfold x
    linarith only [congrArg (· * f t) (h.identity t)]
  have hY := smooth_primitive (h.regs.mul hf) hy
  have hP := smooth_primitive (h.regc.mul hf).neg hp
  have hx : ContDiff ℝ ∞ x := (h.regc.mul hY).add (h.regs.mul hP)
  refine ⟨x,hx,by simp [x,Y,timePrim,h.initc,h.inits],?_,fun t ↦ ?_⟩
  · rw [(dx a).deriv]
    simp [v,P,timePrim,h.initc,h.inits]
  rw [show deriv x = v from funext fun r ↦ (dx r).deriv,(dv t).deriv,sub_sub_cancel]

end RobustWave
