module

public import Solution.Representatives
public import Solution.Threshold

/-! Monotonicity for actual solutions and for all the observation norms, with the two orders of quantification kept separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {b t M N C : ℝ}
    {V V' : Potential X n} {u p h : ℝ × X → Vec n} {q : ℝ × X → ℝ}
    {v : ℝ → (X → Vec n) → ℝ} {W G : Set (ℝ × X)}

theorem upperCost_pos (hC : 0 < C) (M : ℝ) : 0 < upperCost C M :=
  mul_pos hC (Real.exp_pos _)

theorem energyReadout_nonneg (B : Body d X) (b : ℝ) (W G : Set (ℝ × X))
    (u p : ℝ × X → Vec n) (q : ℝ × X → ℝ) (h : ℝ × X → Vec n) :
    0 ≤ energyReadout B b W G u p q h :=
  add_nonneg (Real.sqrt_nonneg _) (l2_nonneg _ _)

theorem energyReadout_mono {W' G' : Set (ℝ × X)} (hw : W ⊆ W') (hg : G ⊆ G')
    (he : Energy B b V u p q) (hh : NormalTrace B b V u p h) :
    energyReadout B b W G u p q h ≤ energyReadout B b W' G' u p q h := by
  exact add_le_add (Real.sqrt_le_sqrt (add_le_add (add_le_add
    (pow_le_pow_left₀ (l2_nonneg _ _) (l2_restrict_mono hw he.1.1.1) 2)
    (pow_le_pow_left₀ (l2_nonneg _ _) (l2_restrict_mono hw he.2.1.1) 2))
    (pow_le_pow_left₀ (l2_nonneg _ _) (l2_restrict_mono hw he.1.2.1.1) 2)))
    (l2_restrict_mono hg hh.1)

theorem XEstimate.mono_window {W' : Set (ℝ × X)} (hx : XEstimate B b W V C)
    (hC : 0 ≤ C) (hw : W ⊆ W') : XEstimate B b W' V C := by
  intro u v h
  exact (hx u v h).trans (mul_le_mul_of_nonneg_left (l2_restrict_mono hw h.1.1) hC)

theorem EEstimate.mono_window {W' G' : Set (ℝ × X)} (hx : EEstimate B b W G V C)
    (hC : 0 ≤ C) (hw : W ⊆ W') (hg : G ⊆ G') : EEstimate B b W' G' V C := by
  intro u p q h he hh
  exact (hx u p q h he hh).trans
    (mul_le_mul_of_nonneg_left (energyReadout_mono hw hg he hh) hC)

theorem XEstimate.mono_cost {C' : ℝ} (hx : XEstimate B b W V C)
    (hC : C ≤ C') : XEstimate B b W V C' := fun u v h ↦
  (hx u v h).trans (mul_le_mul_of_nonneg_right hC (l2_nonneg _ _))

theorem EEstimate.mono_cost {C' : ℝ} (hx : EEstimate B b W G V C)
    (hC : C ≤ C') : EEstimate B b W G V C' := fun u p q h he hh ↦
  (hx u p q h he hh).trans (mul_le_mul_of_nonneg_right hC (energyReadout_nonneg _ _ _ _ _ _ _ _))

theorem OneBall.mono_bound (h : OneBall B b W n N) (hm : M ≤ N) :
    OneBall B b W n M := by
  obtain ⟨C,hC,he⟩ := h
  exact ⟨C,hC,fun V hv ↦ he V (hv.mono hm)⟩

theorem OneBall.mono_window {W' : Set (ℝ × X)} (h : OneBall B b W n M) (hw : W ⊆ W') :
    OneBall B b W' n M := by
  obtain ⟨C,hC,he⟩ := h
  exact ⟨C,hC,fun V hv ↦ (he V hv).mono_window hC.le hw⟩

theorem AllBalls.mono_window {W' : Set (ℝ × X)} (h : AllBalls B b W n) (hw : W ⊆ W') :
    AllBalls B b W' n := fun m hm ↦ (h m hm).mono_window hw

theorem AllBalls.of_cost (hC : 0 < C)
    (h : ∀ M : ℝ, 0 ≤ M → ∀ V : Potential X n,
      InBall B b M V → XEstimate B b W V (upperCost C M)) :
    AllBalls B b W n := fun M hm ↦ ⟨_,upperCost_pos hC M,h M hm⟩

variable {U U' : Set X}

theorem AllBalls.free (h : AllBalls B b (J b ×ˢ U) n) : Free B b U n := by
  obtain ⟨C,hC,hx⟩ := h 0 le_rfl
  exact ⟨C,hC,hx 0 (zero_inBall le_rfl)⟩

theorem WithMargin.allBalls (h : WithMargin B b U n) : AllBalls B b (J b ×ˢ U) n := by
  obtain ⟨U₀,hU,he⟩ := h
  exact he.mono_window (prod_mono Subset.rfl (subset_closure.trans hU.2.2))

theorem timeOne_mono (B : Body d X) (U : Set X) (n : ℕ) :
    Monotone (timeOne B U n) := by
  intro M N h
  apply sInf_le_sInf
  exact image_mono fun _ ht ↦ ⟨ht.1,ht.2.mono_bound h⟩

theorem timeOne_le_all (B : Body d X) (U : Set X) (n : ℕ) (h : 0 ≤ M) :
    timeOne B U n M ≤ timeAll B U n := by
  apply sInf_le_sInf
  exact image_mono fun _ ht ↦ ⟨ht.1,ht.2 M h⟩

theorem timeAll_antitone (B : Body d X) (n : ℕ) : Antitone (fun U ↦ timeAll B U n) := by
  intro U U' h
  apply sInf_le_sInf
  exact image_mono fun _ ht ↦ ⟨ht.1,ht.2.mono_window (prod_mono Subset.rfl h)⟩

theorem timeAll_le_of_allBalls (hb : 0 < b) (h : AllBalls B b (J b ×ˢ U) n) :
    timeAll B U n ≤ ENNReal.ofReal (fullTime b) :=
  sInf_le (mem_image_of_mem _ ⟨hb,h⟩)

theorem le_timeAll {r : ℝ} (h : ∀ b, 0 < b → fullTime b < r →
    ¬AllBalls B b (J b ×ˢ U) n) : ENNReal.ofReal r ≤ timeAll B U n := by
  apply le_sInf
  rintro _ ⟨b,⟨hb,ho⟩,rfl⟩
  exact ENNReal.ofReal_le_ofReal (le_of_not_gt (fun ht ↦ h b hb ht ho))

end RobustWave
