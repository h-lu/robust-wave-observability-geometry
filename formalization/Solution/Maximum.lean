module

public import Solution.SecondTest

/-! Maximum principle for a certificate restricted to a compact hidden subset. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {b : ℝ}
section General
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {f : ℝ × X → ℝ}

theorem Smooth.continuousOn (hf : Smooth B b f) : ContinuousOn f (J b ×ˢ B.D) := by
  obtain ⟨U,_,hs,hd⟩ := hf
  exact hd.continuousOn.mono hs

/-- The maximal value on a closed hidden set meeting the middle cannot be
attained at either end. This does not require noncriticality. -/
theorem hidden_max {A : Set (ℝ × X)} (hc : IsCompact A) (hs : A ⊆ J b ×ˢ B.D)
    (hm : ∃ z ∈ A, z.1 = 0) (hf : Smooth B b f)
    (h0 : ∀ z ∈ A, z.1 = 0 → 0 < f z)
    (he : ∀ z ∈ A, z.1 = -b ∨ z.1 = b → f z < 0) :
    ∃ z ∈ A, z.1 ∈ Ioo (-b) b ∧ IsMaxOn f A z ∧ 0 < f z := by
  obtain ⟨y,hy,hm⟩ := hm
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn ⟨y,hy⟩ (hf.continuousOn.mono hs)
  have hp := (h0 y hy hm).trans_le (hmax hy)
  have ht : -b ≤ z.1 ∧ z.1 ≤ b := (hs hz).1
  exact ⟨z,hz,⟨ht.1.lt_of_ne (fun h ↦ hp.not_ge (he z hz (.inl h.symm)).le),
    ht.2.lt_of_ne (fun h ↦ hp.not_ge (he z hz (.inr h)).le)⟩,hmax,hp⟩
end General

section Flat
variable {A H F : Set (ℝ × Vec d)} {f : ℝ × Vec d → ℝ} {z : ℝ × Vec d}
    {Ω : Set (Vec d)}

theorem Certificate.flat_max (hc : Certificate (flat Ω) b H F)
    (ha : IsCompact A) (hs : A ⊆ J b ×ˢ closure Ω) (hh : A ⊆ H)
    (hm : ∃ z ∈ A, z.1 = 0) :
    ∃ z ∈ A, z.1 ∈ Ioo (-b) b ∧ ∃ f, IsMaxOn f A z ∧
      ContDiffAt ℝ ∞ f z ∧ Light f z ∧
      (z ∈ F → OutNegative (flat Ω) f z.1 z.2) := by
  obtain ⟨f,hf,hl,hb,h0,he⟩ := flat_certificate_iff.mp hc
  obtain ⟨z,hz,ht,hmax,_⟩ := hidden_max ha hs hm hf
    (fun z h ↦ h0 z (hh h)) (fun z h ↦ he z (hh h))
  exact ⟨z,hz,ht,f,hmax,hf.at_flat (hs hz),hl z (hh hz),hb z⟩

theorem light_line_impossible (hm : IsMaxOn f A z) (hf : ContDiffAt ℝ ∞ f z)
    (hl : Light f z) {v : Vec d} (hv : ‖v‖ = 1)
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • ((1 : ℝ),v) ∈ A) : False := by
  let c := fun s : ℝ ↦ z + s • ((1 : ℝ),v)
  have ce : c 0 = z := by simp [c]
  have hmax : IsLocalMax (f ∘ c) 0 := by
    filter_upwards [hc] with s hs
    simpa only [Function.comp_apply,ce] using
      (show f (c s) ≤ f (c 0) from ce.symm ▸ hm hs)
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt c ((1 : ℝ), v) s :=
    .of_forall fun s ↦ by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const ((1 : ℝ),v)).const_add z
  have he := curve_max_test hmax (by rw [ce]; exact hf.of_le (by simp)) hd (hasDerivAt_const 0 ((1 : ℝ),v))
  simp [ce, not_le_of_gt (hl v hv)] at he

theorem inward_impossible (hm : IsMaxOn f A z) (hf : ContDiffAt ℝ ∞ f z)
    {c : ℝ → ℝ × Vec d} {u : ℝ × Vec d} (hc : c 0 = z)
    (hd : HasDerivAt c u 0) (hp : 0 < fderiv ℝ f z u)
    (hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ A) : False := by
  subst z
  have he := increases_right
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd) hp
  obtain ⟨s,hs,hs'⟩ := (hi.and he).exists
  exact hs'.not_ge (hm hs)
end Flat

end RobustWave
