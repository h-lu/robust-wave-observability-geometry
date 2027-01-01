module

public import Solution.Light
public import Solution.Radius

/-! Hidden convex sets and the exact static certificate threshold in Theorem 1.2. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
variable {d : ℕ} {Ω K : Set (Vec d)} {b : ℝ}

/-- Convex light stars obstruct even a moving certificate. No boundary sign
assumption is used for this implication. In particular equality is excluded. -/
theorem Certificate.radius_lt {H F : Set (ℝ × Vec d)}
    (hc : Certificate (flat Ω) b H F) (hb : 0 < b)
    (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hi : K ⊆ closure Ω) (hh : J b ×ˢ K ⊆ H) : radius K < b := by
  obtain ⟨f,hf,hl,_,h0,he⟩ := flat_certificate_iff.mp hc
  by_contra! h
  have hr := hb.trans_le h
  obtain ⟨p,hp⟩ := radius_attained hK.isBounded hne
  have hpk := radius_center_mem hK hne hcv hp
  let L := (fderiv ℝ f (0,p)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))
  obtain ⟨v,hv,hv'⟩ := contact_direction hK hne hp hr L
  apply not_lt_of_ge hv'
  change fderiv ℝ f (0,p) (0,v) < 0
  apply light_vertex hb hv.1
  intro t ht
  have hpt := contact_segment hcv hpk hv hr ⟨abs_nonneg t,(abs_le.mpr ht).trans h⟩
  have hz : (t,p + |t| • v) ∈ H := hh ⟨ht,hpt⟩
  exact ⟨hf.at_flat ⟨ht,hi hpt⟩, hl _ hz, h0 _ hz, he _ hz⟩

/-- A quadratic barrier with a strictly positive middle level. -/
def quadWeight (p : Vec d) (A B C : ℝ) (z : ℝ × Vec d) :=
  A * ‖z.2-p‖ ^ 2 - B * z.1 ^ 2 + C

theorem quadWeight_smooth (p : Vec d) (A B C : ℝ) :
    ContDiff ℝ ∞ (quadWeight p A B C) :=
  ((contDiff_const.mul (ContDiff.norm_sq ℝ (contDiff_snd.sub contDiff_const))).sub
    (contDiff_const.mul (contDiff_fst.pow 2))).add contDiff_const

theorem quadWeight_deriv (p : Vec d) (A B C : ℝ) (z w : ℝ × Vec d) :
    fderiv ℝ (quadWeight p A B C) z w =
      A * (2 * ⟪z.2 - p, w.2⟫) - B * (2 * z.1 * w.1) := by
  have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const p).norm_sq.const_mul A
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).const_mul B
  unfold quadWeight
  rw [((h1.fun_sub h2).add_const C).fderiv]
  simp [two_smul, inner_sub_left]
  ring

theorem quadWeight_light (p : Vec d) {A B : ℝ} (C : ℝ) (h : B < A) (z : ℝ × Vec d) :
    Light (quadWeight p A B C) z := by
  intro v hv
  simp only [quadWeight_deriv, mul_one]
  have h1 := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const p).inner ℝ
    (hasFDerivAt_const v z)).const_mul 2).const_mul A
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul 2).const_mul B
  rw [(h1.fun_sub h2).fderiv]
  simp [fderivInnerCLM_apply, hv]
  linarith

/-- The quadratic construction uses only the footprint at the end faces.
No observation or velocity restrictions are imposed inside the slab. -/
theorem quadratic_certificate {H : Set (ℝ × Vec d)} {p : Vec d} {R : ℝ}
    (hr : 0 ≤ R) (ht : R < b) (hH : ∀ z ∈ H, z.1 = -b ∨ z.1 = b →
      z.2 ∈ closedBall p R) : Certificate (flat Ω) b H ∅ := by
  have hb := hr.trans_lt ht
  have h2 : R^2 / b^2 < 1 :=
    (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ ht hr (by decide))
  obtain ⟨B, hB, hB'⟩ := exists_between h2
  have hB2 := (div_lt_iff₀ (by positivity : 0 < b^2)).mp hB
  let C := (B*b^2 - R^2)/2
  have hC : 0 < C := by dsimp [C]; linarith
  apply flat_certificate_iff.mpr
  refine ⟨quadWeight p 1 B C, flat_smooth.mpr ⟨univ, isOpen_univ, subset_univ _,
    (quadWeight_smooth _ _ _ _).contDiffOn⟩, fun z _ ↦ quadWeight_light p C hB' z,
    fun _ hh ↦ False.elim hh, ?_, ?_⟩
  · intro z _ hz
    simpa [quadWeight, hz] using (add_pos_of_nonneg_of_pos (sq_nonneg ‖z.2 - p‖) hC)
  · intro z hz he
    have hn := mem_closedBall.mp (hH z hz he)
    rw [dist_eq_norm] at hn
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have htb : z.1 ^ 2 = b^2 := by rcases he with he | he <;> simp [he]
    rw [quadWeight, htb, one_mul]
    dsimp [C]
    linarith

/-- Exterior of an interior convex compactum, including the equality case. -/
theorem static_exterior_iff (ho : IsOpen Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hne : K.Nonempty) (hcv : Convex ℝ K) (hb : 0 < b) :
    Static (flat Ω) b (closure Ω \ K) ↔ radius K < b := by
  have hi : K ⊆ closure Ω := hk.trans subset_closure
  have he : K ∩ frontier (closure Ω) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,_,hn⟩
    exact hn (interior_maximal subset_closure ho (hk hx))
  change Certificate (flat Ω) b (J b ×ˢ (closure Ω \ (closure Ω \ K)))
    (J b ×ˢ ((closure Ω \ (closure Ω \ K)) ∩ frontier (closure Ω))) ↔ _
  rw [sdiff_sdiff_right_self, inter_eq_self_of_subset_right hi, he, prod_empty]
  refine ⟨fun hc ↦ hc.radius_lt hb hK hne hcv hi Subset.rfl, fun ht ↦ ?_⟩
  obtain ⟨p,hp⟩ := radius_attained hK.isBounded hne
  exact quadratic_certificate (p := p) (radius_nonneg hne) ht (fun _ hz _ ↦ hp hz.2)

theorem beta_exterior (ho : IsOpen Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hne : K.Nonempty) (hcv : Convex ℝ K) :
    beta (flat Ω) (closure Ω \ K) = ENNReal.ofReal (radius K) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨t,⟨ht,hn⟩,rfl⟩
    exact ENNReal.ofReal_le_ofReal
      (le_of_not_gt (hn ∘ (static_exterior_iff ho hK hk hne hcv ht).mpr))
  · rcases (radius_nonneg hne).eq_or_lt with he | hr
    · rw [← he, ENNReal.ofReal_zero]
      exact bot_le
    · exact le_sSup (mem_image_of_mem _ ⟨hr, fun hc ↦
        (lt_irrefl _) ((static_exterior_iff ho hK hk hne hcv hr).mp hc)⟩)

end RobustWave
