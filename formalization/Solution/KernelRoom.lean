module

public import Solution.KernelHierarchy

/-! Fixed time slab estimates for the one-dimensional carrier, including Gaussian decay. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Transmute

open Aperture Real StarFront.Kernel
local notation "Sm" => ContDiff ℝ ∞
local notation "E" => Plane
local notation "θ" => ((1,0):E)
local notation "ξ" => ((0,axis 0):E)
variable {T M N t s a b : ℝ} {z : E} {f g : E → ℂ} {m k : ℕ} {v : Bool}


structure Room (M T : ℝ) : Prop where
  size : 1 ≤ M
  far : Far 1 M T

theorem room_exists (hm : 1 ≤ M) : ∃ T, Room M T :=
  ⟨_,hm,le_rfl⟩

namespace Room
variable (h : Room M T)
include h

theorem patch (hn : 1 ≤ N) (hz : ‖z‖ ≤ M) : StarFront.Kernel.Patch (0:Vec 1) M T N z :=
  ⟨hn,h.size,h.far,(Real.norm_eq_abs _).symm.le.trans ((norm_fst_le _).trans hz),
    by rw [sub_zero]; exact (norm_snd_le _).trans hz⟩

theorem pos : 0 < T := (h.patch le_rfl (z := 0)
  (by rw [norm_zero]; exact zero_le_one.trans h.size)).Tpos

theorem enter (hn : 1 ≤ N) (ht : |t| ≤ M) (hs : |s| ≤ M) :
    StarFront.Kernel.Patch (0:Vec 1) M T N (pt t s) :=
  ⟨hn,h.size,h.far,ht,by rw [norm_pt]; exact hs⟩

theorem chain : Chain (fun j N ↦ wave j (0:Vec 1) T N) M (envelope 0 T) := by
  refine ⟨fun j N ↦ wave_reg _ _ h.pos _,fun j ↦ ?_,fun j ↦ ?_,fun _ _ ↦ (exp_pos _).le⟩
  · refine ⟨-D θ (distC (0:Vec 1) T),(D_reg (distC_reg _ h.pos) _).neg,fun N ↦ ?_⟩
    rw [D_wave _ _ h.pos]
    ext1 z
    simp only [Pi.neg_apply,Pi.mul_apply]
    ring
  refine ⟨cosh 1^j,by positivity,fun N hn z hz ↦ ?_⟩
  have hu := upper_basic 1 j (N * (T:ℂ)) (zero_le_one.trans (h.patch hn hz).arg_ge_one)
  rw [carrier_norm] at hu
  simpa [wave,argument,mul_comm] using hu

theorem control (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, 1 ≤ N → ∀ t, |t| ≤ M → ∀ s, |s| ≤ M →
      ‖tick k (wave 0 0 T N) (pt t s)‖ ≤ C * N^k * exp (-N * (s^2 / (6*T))) := by
  obtain ⟨C,hC,hc⟩ := h.chain.control k 0 (f := 1) contDiff_const
  refine ⟨C,hC,fun N hn t ht s hs ↦ ?_⟩
  have hz : ‖pt t s‖ ≤ M := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨ht,by simpa [sub_zero] using (norm_pt (t:=t) s).trans_le hs⟩
  have hh := hc N hn _ hz
  rw [one_mul] at hh
  have hl := (h.enter hn ht hs).width_bounds.1
  rw [norm_pt,sq_abs] at hl
  have hp := zero_le_one.trans hn
  exact hh.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hp))) (by positivity))
end Room

end Transmute

end RobustWave
