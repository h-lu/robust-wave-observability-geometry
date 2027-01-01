module

public import Solution.PatternMotion

/-! A bounded linear choice of coefficient motions from finitely many bounded pattern witnesses. -/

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

variable {P : (I → ℝ) → Jet d}

def liftCost (d : ℕ) (K : ℝ) := (2+3*(d:ℝ))*K

theorem Patterns.lift (h : Patterns A M K) (hK : liftCost d K ≤ L)
    (hp : Continuous P) (hb : ∀ u ∈ cube I, ‖P u‖ ≤ L)
    (ha : ∀ u v, P u - P v = A (u-v)) : Nonempty (Lift M L P) := by
  obtain ⟨a,ha₀,ha'⟩ := h.value
  obtain ⟨b,hb₀,hb'⟩ := h.time
  choose c hc using h.space
  choose e he using h.cross
  choose g hg using h.diag
  let move := fun (w : Row d) (y : Flat d) ↦ w.1 • a + w.2.1 • b +
      (∑ i, w.2.2 i • c i) + (∑ i, y.2 i • e i) + y.1 • ∑ i, g i
  refine ⟨⟨hp,hb,move,?_,?_,?_⟩⟩
  · intro w y i
    let r := max ‖w‖ ‖y‖
    have hr : 0 ≤ r := (norm_nonneg w).trans (le_max_left ..)
    have hrw : ‖w‖ ≤ r := le_max_left ..
    have hry : ‖y‖ ≤ r := le_max_right ..
    have hu {s t : ℝ} (hs : ‖s‖ ≤ r) (ht : |t| ≤ K) : |s*t| ≤ r*K := by
      rw [abs_mul,← Real.norm_eq_abs s]
      exact mul_le_mul hs ht (abs_nonneg t) hr
    have hu₀ (f : Fin d → ℝ) (hf : ∀ j, |f j| ≤ r*K) :
        |∑ j, f j| ≤ (d:ℝ)*(r*K) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hf j)
    have hu₁ : ‖w.2‖ ≤ r := (norm_snd_le w).trans hrw
    have hu₂ : ‖w.2.2‖ ≤ r := (norm_snd_le w.2).trans hu₁
    simp only [move,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add
          (hu ((norm_fst_le w).trans hrw) (ha' i)) (hu ((norm_fst_le w.2).trans hu₁) (hb' i))))
          (hu₀ _ fun j ↦ hu ((PiLp.norm_apply_le w.2.2 j).trans hu₂) ((hc j).2 i))))
        (hu₀ _ fun j ↦ hu ((PiLp.norm_apply_le y.2 j).trans ((norm_snd_le y).trans hry))
          ((he j).2 i)))) (hu₀ _ fun j ↦ hu ((norm_fst_le y).trans hry) ((hg j).2 i))).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right hK hr)
    unfold liftCost; exact le_of_eq (by ring)
  · intro w y w' y'
    simp only [move,Prod.fst_sub,Prod.snd_sub,PiLp.sub_apply,sub_smul,Finset.sum_sub_distrib]
    abel
  · intro u v w y huv
    have heq : A (move w y) = standard M w y := by
      simp only [move,map_add,map_smul,map_sum,ha₀,hb₀,(hc _).1,(he _).1,(hg _).1]
      rfl
    rw [ha,huv,heq]; exact standard_motion ..

end Select

end RobustWave
