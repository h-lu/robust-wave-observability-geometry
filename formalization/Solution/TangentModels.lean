module

public import Solution.TangentDrive

/-! A uniformly bounded bank of ideal cosine and sine jets at two fixed frequencies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Metric Real
open scoped NNReal
variable {d n : ℕ} {I J : Type*} {r s K L M : ℝ}
namespace Screen
variable (E : Vec n →ₗᵢ[ℝ] Vec d)


def model (C : Pencil d) (i : ColumnIndex d) :=
  if i.2 then sine (C.tone i.1) else cosine (C.tone i.1)

theorem tensor_bound {p : Flat d} (hp : ‖p‖ ≤ 2) : ‖tensor p p‖ ≤ 8 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have h₁ : |p.1| ≤ 2 := by simpa using (norm_fst_le p).trans hp
  have h₂ : ‖p.2‖ ≤ 2 := (norm_snd_le p).trans hp
  have ha : |x.1| ≤ ‖x‖ := by simpa using norm_fst_le x
  have h : |pairing p x| ≤ 4*‖x‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [mul_le_mul h₁ ha (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
      (abs_real_inner_le_norm p.2 x.2).trans
        (mul_le_mul h₂ (norm_snd_le x) (norm_nonneg _) (by norm_num))]
  rw [tensor_eval,norm_smul,Real.norm_eq_abs]
  linarith only [mul_le_mul h hp (norm_nonneg _) (by positivity)]

variable (C : Pencil d)

theorem tone_bound (hl : C.l = 1) (hm : C.N = 0) (i : ToneIndex d) : ‖C.tone i‖ ≤ 2 := by
  simp only [Pencil.tone,phase,Pencil.freq,Pencil.length,hl,hm,Prod.norm_def,Real.norm_eq_abs,
    norm_smul,Pencil.ray_unit]
  split <;> norm_num [abs_of_nonneg (sqrt_nonneg _),sqrt_le_iff]

theorem model_bound (hl : C.l = 1) (hm : C.N = 0) (i : ColumnIndex d) :
    ‖model C i‖ ≤ 8 := by
  have ht := tone_bound C hl hm i.1
  have hd := tensor_bound ht
  unfold model
  split
  · rw [sine,firstJet,Prod.norm_def]
    exact max_le (by rw [Prod.norm_def]; exact max_le (by simp) (by linarith)) (by simp)
  rw [cosine,Prod.norm_def]
  exact max_le (by simp [Prod.norm_def]) (by rw [norm_neg]; exact hd)

def number (d : ℕ) := (Fintype.card (ColumnIndex d) : ℝ)
def cost (d : ℕ) (r : ℝ) := liftCost d (10 * (Arc.recovery r * 1)) + number d*8

theorem cost_nonneg (d : ℕ) (r : ℝ) : 0 ≤ cost d r := by
  unfold cost liftCost number Arc.recovery
  positivity

theorem ideal (hl : C.l = 1) (hm : C.N = 0) :
    Nonempty (Lift 0 (cost d C.r) (synth (model C))) := by
  have hp := C.patterns (A:=synth (model C)) zero_le_one fun i ↦ by
    constructor
    · simpa only [model,ite_false,Bool.false_eq_true,Pencil.tone] using
        makes_one (model C) (i,false)
    simpa only [model,ite_true,Pencil.tone] using makes_one (model C) (i,true)
  rw [hm,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero] at hp
  apply hp.lift (le_add_of_nonneg_right (by unfold number; positivity))
    (synth (model C)).continuous_of_finiteDimensional _ (fun u v ↦ (map_sub _ u v).symm)
  intro u hu
  have hh (i : ColumnIndex d) : ‖u i • model C i‖ ≤ 8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu.1 i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.2 i)).trans (model_bound C hl hm i)
  apply le_trans _ (le_add_of_nonneg_left (by unfold liftCost Arc.recovery; positivity))
  apply (norm_sum_le _ _).trans
  simpa [number] using Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ hh i

end Screen

end Select

end RobustWave
