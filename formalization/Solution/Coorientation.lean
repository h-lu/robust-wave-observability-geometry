module

public import Solution.Continuity

/-! A regular local sublevel set determines the outward conormal up to a positive factor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Real
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem dual_halfspace {l m : A →L[ℝ] ℝ} (hl : l ≠ 0) (hm : m ≠ 0)
    (h : ∀ v, 0 < l v → 0 ≤ m v) : ∃ c : ℝ, 0 < c ∧ m = c • l := by
  obtain ⟨u,hu⟩ := positive_direction hl
  let e := (l u)⁻¹ • u
  have he : l e = 1 := by simp [e,hu.ne']
  have hker (v : A) (hv : l v = 0) : m v = 0 := by
    by_contra hn
    have ht := h (e - ((m e+1)/m v) • v) (by simp [he,hv])
    rw [map_sub,map_smul m ((m e+1)/m v),smul_eq_mul,div_mul_cancel₀ _ hn] at ht
    linarith
  have heq : m = m e • l := by
    apply ContinuousLinearMap.ext
    intro v
    have hk := hker (v - (l v) • e) (by simp [he])
    rw [map_sub,map_smul,smul_eq_mul] at hk
    rw [smul_apply,smul_eq_mul,mul_comm]
    exact sub_eq_zero.mp hk
  refine ⟨m e,lt_of_le_of_ne (h e (he.symm ▸ one_pos)) ?_,heq⟩
  exact fun h ↦ hm (by rw [heq,← h,zero_smul])

theorem defining_proportional {ρ σ : A → ℝ} {y : A}
    (hρ : DifferentiableAt ℝ ρ y) (hσ : DifferentiableAt ℝ σ y)
    (hρ0 : ρ y = 0) (hσ0 : σ y = 0)
    (hρd : fderiv ℝ ρ y ≠ 0) (hσd : fderiv ℝ σ y ≠ 0)
    (he : ∀ᶠ w in 𝓝 y, σ w ≤ 0 → ρ w ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ σ y = c • fderiv ℝ ρ y := by
  apply dual_halfspace hρd hσd
  intro v hv
  by_contra! hn
  have ht : 0 < fderiv ℝ (-σ) y v := by
    rw [hσ.hasFDerivAt.neg.fderiv,neg_apply]
    exact neg_pos.mpr hn
  obtain ⟨s,hs,hs',hi⟩ := ((ray_increases hρ hv).and ((ray_increases hσ.neg ht).and
    ((ray_tendsto y v).eventually he))).exists
  exact (hρ0 ▸ hs : 0 < ρ (y + s • v)).not_ge (hi ((neg_lt_neg_iff.mp hs').trans_eq hσ0).le)

end Real
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}

variable [IsManifold (Iₑ d) ∞ X]

omit [IsManifold (Iₑ d) ∞ X] in
theorem DefinesWall.near (hρ : DefinesWall B p ρ) (hB : Admissible B) :
    ∀ᶠ x in 𝓝 p, x ∈ (chartAt (Vec d) p).source ∧
      fderiv ℝ ρ (chartAt (Vec d) p x) ≠ 0 ∧
      (∀ᶠ y in 𝓝 (chartAt (Vec d) p x), (chartAt (Vec d) p).symm y ∈ B.D ↔ ρ y ≤ 0) ∧
      (x ∈ frontier B.D → ρ (chartAt (Vec d) p x) = 0) := by
  let c := chartAt (Vec d) p
  have hc : ContinuousAt c p := c.continuousAt (mem_chart_source _ _)
  have hd := hρ.1.continuous_fderiv (by simp)
  have hsign : ∀ᶠ x in 𝓝 p, x ∈ B.D ↔ ρ (c x) ≤ 0 := by
    filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _),
      hc.eventually hρ.2.2.2] with x hx hi
    rwa [c.left_inv hx] at hi
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _),
    hc.eventually (hd.continuousAt.eventually (isOpen_ne.mem_nhds hρ.2.2.1)),
    hc.eventually hρ.2.2.2.eventually_nhds,hsign.eventually_nhds] with x hx hn he hh
  refine ⟨hx,hn,he,?_⟩
  intro h
  have hm : x ∈ B.D := by
    have hcx := h.1
    rw [← hB.2.2.2.1,closure_closure,hB.2.2.2.1] at hcx
    exact hcx
  refine le_antisymm (hh.self_of_nhds.mp hm) ?_
  by_contra! ht
  apply h.2
  apply mem_interior_iff_mem_nhds.mpr
  have hu := (hρ.1.continuous.continuousAt.comp (c.continuousAt hx)).eventually (gt_mem_nhds ht)
  filter_upwards [hh,hu] with w hw hw'
  exact hw.mpr hw'.le

end RobustWave
