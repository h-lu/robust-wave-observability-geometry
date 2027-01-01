module

public import Solution.Columns

/-! On the covering balls the columns are exactly scaled plane waves on a neighborhood. Away from the supports their entire jets vanish. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront
namespace Station
variable {S : Station P} {Q : Batch P}

theorem profile_in {i : ToneIndex d} (h : ‖(S.profileAt Q i z).2.2‖ < 1/2) :
    physical (S.K Q) (S.wave Q i) S.c =ᶠ[𝓝 z] carrier (S.wave Q i) := by
  have hc := (S.profile_reg Q i).continuous.snd.snd.norm
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
  unfold profileAt driftV at hy
  unfold physical packet
  rw [Pi.mul_apply,Function.comp_apply,series_in _ _ hy,mul_one]

theorem profile_out {i : ToneIndex d} (h : 1 < ‖(S.profileAt Q i z).2.2‖) :
    physical (S.K Q) (S.wave Q i) S.c =ᶠ[𝓝 z] (0 : Flat d → ℂ) := by
  have hc := (S.profile_reg Q i).continuous.snd.snd.norm
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with y hy
  unfold profileAt driftV at hy
  unfold physical packet
  rw [Pi.mul_apply,Function.comp_apply,series_out _ _ hy,mul_zero,Pi.zero_apply]

theorem column_out {i : ColumnIndex d} (h : ¬ S.onRay Q i.1 z) :
    S.column Q i =ᶠ[𝓝 z] (0 : Flat d → ℝ) := by
  rw [onRay,not_and_or] at h
  rcases h with ht|hx
  · filter_upwards [time_out (not_le.mp ht)] with y hy
    simp [column,hy]
  · filter_upwards [profile_out (not_le.mp hx)] with y hy
    simp [column,raw,hy]

theorem column_off (h : ¬ S.tube Q z) (i : ColumnIndex d) :
    S.column Q i =ᶠ[𝓝 z] (0 : Flat d → ℝ) := column_out (fun he ↦ h he.tube)

theorem cover_off (h : ¬ S.tube Q z) :
    S.cover Q =ᶠ[𝓝 z] (0 : Flat d → ℝ) := cover_out (not_le.mp (mt cover_tube h))

theorem near.column (hn : S.near Q z) (i : ColumnIndex d) :
    S.column Q i =ᶠ[𝓝 z] Q.side S.c • (S.pencil Q).wave i := by
  filter_upwards [time_in hn.inner,profile_in (hn.flat i.1)] with y ht hp
  simp only [Station.column,raw,Pi.smul_apply,Pi.mul_apply,ht,Pi.one_apply,one_mul,Function.comp_apply,hp]
  unfold Pencil.wave part
  split
  · rw [Complex.imCLM_apply,im_carrier]; rfl
  · rw [Complex.reCLM_apply,re_carrier]; rfl

theorem time_column (h : |S.dt z| < S.span/2) (Q : Batch P) (i : ColumnIndex d) :
    S.column Q i =ᶠ[𝓝 z] Q.side S.c • S.raw Q i := by
  filter_upwards [time_in h] with y ht
  simp [column,ht]

end Station

end Packet

end RobustWave
