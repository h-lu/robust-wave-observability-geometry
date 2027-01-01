module

public import Solution.FirstContact

/-! Proof of the two-sided strict angular bound by first contact with the rotating tests. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}
open scoped Real
variable (P : Frame W a) {y : Vec 2} {d r s u w : ℝ}
variable {l c : ℝ}

def Frame.rel (d s l : ℝ) (z : ℝ × Vec 2) := s * P.angle d z - P.chi d s l z.1
def Frame.arc (d l : ℝ) (z : ℝ × Vec 2) := Real.arcsin (thick a d l z / P.R d z)
def Frame.excess (d s l : ℝ) (z : ℝ × Vec 2) := P.rel d s l z + P.arc d l z

theorem Frame.Rpos (D : Contact W b F) (L : Long P b d) (hz : z ∈ slab F d) : 0 < P.R d z :=
  lt_of_lt_of_le (by linarith [P.apos]) (P.radius_bounds D L hz.1 hz.2).1

theorem Frame.rel_cont (D : Contact W b F) (L : Long P b d) (hz : z ∈ slab F d)
    (s l : ℝ) : ContinuousAt (P.rel d s l) z := by
  unfold rel
  exact (continuousAt_const.mul (P.angle_cont D L hz.1 hz.2)).sub (by unfold chi; fun_prop)

theorem Frame.excess_cont (D : Contact W b F) (L : Long P b d) (hz : z ∈ slab F d)
    (s l : ℝ) : ContinuousAt (Function.uncurry (P.excess d s)) (l,z) := by
  have h := (P.angle_cont D L hz.1 hz.2).comp (x := (l,z)) continuousAt_snd
  unfold Function.uncurry excess rel arc
  apply ContinuousAt.add
  · exact (continuousAt_const.mul h).sub (by unfold chi; fun_prop)
  · apply Real.continuousAt_arcsin.comp (f := fun w : ℝ × (ℝ × Vec 2) ↦
      thick a d w.1 w.2 / P.R d w.2)
    exact ContinuousAt.div (by unfold thick A q coeff; fun_prop) (by fun_prop) (P.Rpos D L hz).ne'

theorem Frame.arc_spec (D : Contact W b F) (L : Long P b d) (hz : z ∈ slab F d)
    (hl : l ∈ Icc (0:ℝ) 1) :
    0 ≤ P.arc d l z ∧ P.arc d l z < π/2 ∧ P.R d z * Real.sin (-P.arc d l z) = -thick a d l z := by
  have hr := P.Rpos D L hz
  have hp := (mul_pos (half_pos μpos) P.apos).le.trans
    (thick_low (z := z) P.apos L.small hl hz.2)
  have h₁ := div_nonneg hp hr.le
  have h₂ := (div_lt_one hr).mpr (P.thick_lt D L hz.1 hz.2 hl)
  refine ⟨Real.arcsin_nonneg.mpr h₁,Real.arcsin_lt_pi_div_two.mpr h₂,?_⟩
  rw [arc,Real.sin_neg,Real.sin_arcsin (by linarith) h₂.le,mul_neg,mul_div_cancel₀ _ hr.ne']

theorem Frame.excess_start (D : Contact W b F) (L : Long P b d) (hz : z ∈ slab F d)
    (hl : l ∈ Icc (0:ℝ) 1) (hs : s = 1 ∨ s = -1)
    (h : l = 0 ∨ z.1 = -d ∨ z.1 = d) : P.excess d s l z < 0 := by
  have hu := thick_start P.apos L.small (D.norm_le hz.1) h
  have hp := (mul_pos (half_pos μpos) P.apos).le.trans
    (thick_low (z := z) P.apos L.small hl hz.2)
  have he := P.initial_angle D L hz.1 hz.2 hs hp hu
  have h₀ : l*sweep a d z.1 = 0 := by
    rcases h with rfl|he'
    · rw [zero_mul]
    · rw [sweep_zero _ he',mul_zero]
  unfold excess rel arc chi
  linarith

theorem Frame.excess_peak (D : Contact W b F) (L : Long P b d) (hz : z ∈ slab F d)
    (hl : l ∈ Icc (0:ℝ) 1) (hs : s = 1 ∨ s = -1)
    (he : P.excess d s l z = 0) (hm : ∀ y ∈ slab F d, P.excess d s l y ≤ 0) : False := by
  have ht : |z.1| < d := by
    by_contra hh
    exact (P.excess_start D L hz hl hs (Or.inr (slab_endpoint hz.2 hh))).ne he
  have h₀ : P.rel d s l z = -P.arc d l z := eq_neg_of_add_eq_zero_left he
  have h₁ : P.turnTest d s l z = 0 := by
    rw [P.test_eq hs]
    change P.R d z * Real.sin (P.rel d s l z) + _ = 0
    rw [h₀,(P.arc_spec D L hz hl).2.2,neg_add_cancel]
  apply P.exclude_touch D L hz.1 ht hl hs h₁
  have h₂ : -(π/2) < P.rel d s l z := by linarith [(P.arc_spec D L hz hl).2.1]
  have h₃ := (P.rel_cont D L hz s l)
  filter_upwards [slab_interior (F := F) ht,eventually_nhdsWithin_of_eventually_nhds
    (continuousAt_const.eventually_lt h₃ h₂)] with y hy hy'
  obtain ⟨ha,hb,hc⟩ := P.arc_spec D L hy hl
  have hh : P.rel d s l y + P.arc d l y ≤ 0 := hm y hy
  have hh' : Real.sin (P.rel d s l y) ≤ Real.sin (-P.arc d l y) :=
    Real.strictMonoOn_sin.monotoneOn ⟨hy'.le,by linarith [Real.pi_pos]⟩
      ⟨by linarith,by linarith [Real.pi_pos]⟩ (by linarith)
  rw [h₁,P.test_eq hs]
  change P.R d y * Real.sin (P.rel d s l y) + _ ≤ 0
  linarith [mul_le_mul_of_nonneg_left hh' (P.Rnonneg d y)]

theorem Frame.angle_bound (D : Contact W b F) (L : Long P b d) (hz : z ∈ slab F d)
    (hs : s = 1 ∨ s = -1) : s * P.angle d z < π - P.saving s + a - sweep a d z.1 := by
  have hl := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h : P.excess d s 1 z < 0 := by
    by_contra! he
    obtain ⟨l,h₁,y,hy,h₂,h₃⟩ := first_touch (g := P.excess d s) (D.slab_compact d)
      (fun l _ _ hw ↦ P.excess_cont D L hw s l)
      (fun _ hw ↦ P.excess_start D L hw (left_mem_Icc.mpr zero_le_one) hs (.inl rfl)) ⟨z,hz,he⟩
    exact P.excess_peak D L hy h₁ hs h₂ h₃
  unfold excess rel chi at h
  linarith [(P.arc_spec D L hz hl).1]


end DiskUpper

end RobustWave
