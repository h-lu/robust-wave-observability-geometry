module

public import Solution.TuneRadius

/-! Bounding the scalar residual in a solved combination of physical columns. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Sensor

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Measurement Select Lorentz.Repair
open Waves (Slot)
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Directions d m} {P : Model d} {l h N t : ℝ}
variable (S : Sensor L y E) (N l : ℝ)
local notation "sl" => Lorentz.Repair.entry


theorem solve {k : ℕ} {G : Fin k → Select.Jet m} {A : Fin k → E} {b : Fin k → ℝ}
    {K H M s δ : ℝ} {J : Select.Jet m}
    (hs : Solves K A)
    (hz : ∀ i, ∃ z, S.input z = A i ∧ G i = S.read N l (z,b i))
    (hK : 0 ≤ K) (hc : K*H ≤ M)
    (he : ∀ i, k * (M * |b i|) ≤ δ) (hd : 0 ≤ δ)
    (w : Signal d) (hw : ‖S.input w‖ ≤ H)
    (ht : ∀ a : ℝ, |a| ≤ δ → ‖S.read N l (w,a) - J‖ ≤ s) :
    ∃ j, Makes (synth G) M j ∧ ‖j - J‖ ≤ s := by
  choose z hin hz' using hz
  have hh : Solves K (fun i ↦ S.input (z i)) := by simp_rw [hin];exact hs
  obtain ⟨a,ha,ha'⟩ := S.matches_rows N l hh hz' w
  have hb (i : Fin k) : |a i| ≤ M := by
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm a i).trans (ha.trans ((mul_le_mul_of_nonneg_left hw hK).trans hc))
  refine ⟨synth G a,⟨a,rfl,hb⟩,?_⟩
  rw [ha']
  apply ht
  by_cases hk : k = 0
  · subst k
    simpa using hd
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h₀ (i) : |a i * b i| ≤ δ / k := by
    rw [abs_mul,le_div_iff₀ hk',mul_comm _ (k:ℝ)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _))
      hk'.le).trans (he i)
  apply (Finset.sum_le_sum (fun i _ ↦ h₀ i)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_div_cancel₀ _ hk'.ne').le

end Recovery.Sensor

end RobustWave
