module

public import Solution.JetPatterns

/-! Two frequencies and opposite directions give controlled value, gradient, and the required trace-free Hessians. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
open Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {f g : Flat d → ℝ} {z x y p : Flat d} {u h : ℝ}
variable {A : (I → ℝ) →ₗ[ℝ] Jet d} {j k : Jet d} {M : ℝ}
variable {e : Vec d} {freq alt l : ℝ}

theorem cos_value (e : Vec d) (h : freq^2 = l^2-M) (h' : alt^2 = (2*l)^2-M) :
    (4:ℝ) • (cosine (phase freq l e) + cosine (phase freq l (-e))) -
    (cosine (phase alt (2*l) e) + cosine (phase alt (2*l) (-e))) =
      (6:ℝ) • valueJet (d := d) M := by
  rw [cos_even e h,cos_even e h']; module

theorem Makes.cancel (hK : 0 ≤ K) {s : ℝ} (hs : 1 ≤ |s|) (hj : Makes A K (s • j)) :
    Makes A K j := by
  have h : 0 < |s| := by linarith
  have hh := (hj.smul s⁻¹).relax (show |s⁻¹| * K ≤ K by
    rw [abs_inv]; exact mul_le_of_le_one_left hK (inv_le_one_of_one_le₀ hs))
  rwa [smul_smul,inv_mul_cancel₀ (abs_pos.mp h),one_smul] at hh

structure Patterns (A : (I → ℝ) →ₗ[ℝ] Jet d) (M K : ℝ) : Prop where
  nonneg : 0 ≤ K
  value : Makes A K (valueJet M)
  time : Makes A K (firstJet (1,0))
  space : ∀ i, Makes A K (firstJet (0,axis i))
  cross : ∀ i, Makes A K (secondJet (mix (axis i)))
  diag : ∀ i, Makes A K (secondJet (diagonal (axis i)))

theorem wave_patterns (hd : 2 ≤ d) (hK : 0 ≤ K) (hl : 1 ≤ l) (hf : 1 ≤ freq)
    (he : freq^2 = l^2-M) (ha : alt^2 = (2*l)^2-M)
    (h : ∀ i : Fin d, ∀ e ∈ ({axis i,-axis i} : Set (Vec d)),
      Waves A K freq l e ∧ Waves A K alt (2*l) e) :
    Patterns A M (10*K) := by
  have hp (i : Fin d) := h i (axis i) (by simp)
  have hm (i : Fin d) := h i (-axis i) (by simp)
  have hc (i) := (hp i).1.c.add (hm i).1.c
  have hc' (i) := (hp i).2.c.add (hm i).2.c
  let i : Fin d := ⟨0,by omega⟩
  have h' : 0 ≤ 10*K := by positivity
  refine ⟨h',?_,?_,fun j ↦ ?_,fun j ↦ ?_,fun j ↦ ?_⟩
  · apply Makes.cancel h' (s := 6) (by norm_num)
    rw [← cos_value (axis i) he ha]
    exact (((hc i).smul 4).sub (hc' i)).relax (by rw [abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith)
  · apply Makes.cancel h' (s := -2*freq) (by rw [abs_mul,abs_of_pos (by linarith : 0 < freq)]; norm_num; linarith)
    rw [← sine_time (axis i) freq l]
    exact ((hp i).1.s.add (hm i).1.s).relax (by linarith)
  · apply Makes.cancel h' (s := 2*l) ((show 1 ≤ 2*l by linarith).trans (le_abs_self _))
    rw [← sine_space (axis j) freq l]
    exact ((hp j).1.s.sub (hm j).1.s).relax (by linarith)
  · apply Makes.cancel h' (s := 2*freq*l) ((show 1 ≤ 2*freq*l by nlinarith).trans (le_abs_self _))
    rw [← cos_mix (axis j) freq l]
    exact ((hp j).1.c.sub (hm j).1.c).relax (by linarith)
  · apply Makes.cancel h' (s := 6*l^2) ((show 1 ≤ 6*l^2 by nlinarith).trans (le_abs_self _))
    rw [← cos_diag (axis j) he ha]
    exact ((hc j).sub (hc' j)).relax (by linarith)

end Select

end RobustWave
