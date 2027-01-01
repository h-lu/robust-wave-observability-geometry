module

public import Solution.TimeRestriction

/-! The limit as the ball grows uses an infimum of times. It says nothing about attainment at an endpoint. -/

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

variable {U : Set X}

theorem timeOne_lt_iff (hb : 0 < b) :
    timeOne B U n M < ENNReal.ofReal (fullTime b) ↔
      ∃ a ∈ Ioo 0 b, OneBall B a (J a ×ˢ U) n M := by
  have hb' : 0 < fullTime b := mul_pos (by norm_num) hb
  unfold timeOne
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_,⟨a,⟨ha,ho⟩,rfl⟩,hlt⟩
    have h := (ENNReal.ofReal_lt_ofReal_iff hb').mp hlt
    unfold fullTime at h
    exact ⟨a,⟨ha,by linarith⟩,ho⟩
  · rintro ⟨a,⟨ha,hab⟩,ho⟩
    exact ⟨_,mem_image_of_mem _ ⟨ha,ho⟩,(ENNReal.ofReal_lt_ofReal_iff hb').mpr
      (mul_lt_mul_of_pos_left hab (by norm_num))⟩

variable [SFinite B.vol]

theorem oneBall_of_timeOne_lt (hb : 0 < b)
    (h : timeOne B U n M < ENNReal.ofReal (fullTime b)) :
    OneBall B b (J b ×ˢ U) n M := by
  obtain ⟨a,ha,ho⟩ := (timeOne_lt_iff hb).mp h
  exact ho.longer ha.2.le

theorem timeAll_eq_iSup (B : Body d X) [SFinite B.vol] (U : Set X) (n : ℕ) :
    timeAll B U n = ⨆ M : ℝ, timeOne B U n M := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,hlt⟩ := exists_between h
    have htop := (hlt.trans_le le_top).ne
    have hpos : 0 < r := bot_le.trans_lt hr
    let b := r.toReal / 2
    have hb : 0 < b := half_pos (ENNReal.toReal_pos hpos.ne' htop)
    have he : ENNReal.ofReal (fullTime b) = r := by
      rw [fullTime,show 2*b = r.toReal by unfold b; ring,ENNReal.ofReal_toReal htop]
    have ho : AllBalls B b (J b ×ˢ U) n := by
      intro M _
      exact oneBall_of_timeOne_lt hb (by rw [he]; exact (le_iSup _ M).trans_lt hr)
    exact hlt.not_ge ((timeAll_le_of_allBalls hb ho).trans_eq he)
  · exact iSup_le fun M ↦ ((timeOne_mono B U n) (le_max_left M 0)).trans
      (timeOne_le_all B U n (le_max_right M 0))

/-- This includes the case of infinite robust time. -/
theorem timeOne_tendsto (B : Body d X) [SFinite B.vol] (U : Set X) (n : ℕ) :
    Tendsto (timeOne B U n) atTop (𝓝 (timeAll B U n)) := by
  rw [timeAll_eq_iSup]
  exact tendsto_atTop_iSup (timeOne_mono B U n)

theorem timeAll_threshold (hb : 0 < b)
    (h : timeAll B U n < ENNReal.ofReal (fullTime b)) :
    AllBalls B b (J b ×ˢ U) n := by
  intro M hm
  exact oneBall_of_timeOne_lt hb ((timeOne_le_all B U n hm).trans_lt h)

end RobustWave
