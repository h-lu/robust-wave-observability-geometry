module

public import Solution.CriticalLimit

/-! Normalize by epsilon plus the sum of the absolute angular derivatives. Compactness selects simultaneous limits even if the whole gradient tends to zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → E} {x : E} {z : ℕ → E} {a b c k l : E → ℝ}
    {A B C D F G L M N T : ℝ}
local notation "Sm" => ContDiff ℝ ∞
namespace Frame
variable {J : Frame E} {h : E → ℝ}
namespace Vanishing
variable (S : Vanishing J h x z)
include S

theorem subseq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Vanishing J h x (z ∘ φ) :=
  ⟨S.sh,S.rg,S.rm,S.rl,S.ez,fun n ↦ S.pos (φ n),S.seq.comp hφ,
    (show Tendsto _ _ _ from S.small).comp hφ,
    (show Tendsto _ _ _ from S.small₁).comp hφ,
    (show Tendsto _ _ _ from S.small₂).comp hφ,
    (show Tendsto _ _ _ from S.small₃).comp hφ⟩

theorem select : ∃ (u : ℕ → E) (k : E → ℝ), Nonempty (BlowUp J h x u k) := by
  let d (y : E) := J.ε y + |J.w₁ h y| + |J.w₂ h y|
  let f (n : ℕ) := (J.ε (z n) / d (z n),J.w₁ h (z n)/d (z n),J.w₂ h (z n)/d (z n))
  have hd n : 0 < d (z n) := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (S.pos n) (abs_nonneg _)) (abs_nonneg _)
  have h (n : ℕ) : (f n).1 + |(f n).2.1| + |(f n).2.2| = 1 := by
    simp only [f,abs_div,abs_of_pos (hd n)]
    rw [← add_div,← add_div]
    exact div_self (hd n).ne'
  have H (n : ℕ) : f n ∈ Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
    have ha := h n
    have he : 0 ≤ (f n).1 := (div_pos (S.pos n) (hd n)).le
    have hp : |(f n).2.1| ≤ 1 := by linarith only [he,ha,abs_nonneg (f n).2.2]
    have hq : |(f n).2.2| ≤ 1 := by linarith only [he,ha,abs_nonneg (f n).2.1]
    exact ⟨⟨he,by linarith only [ha,abs_nonneg (f n).2.1,abs_nonneg (f n).2.2]⟩,
      abs_le.mp hp,abs_le.mp hq⟩
  obtain ⟨⟨e,p,q⟩,_,φ,hφ,ht⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq H
  simp only [nhds_prod_eq] at ht
  have hd' : Continuous d :=
    (J.se.continuous.add (J.sw₁ S.sh).continuous.abs).add (J.sw₂ S.sh).continuous.abs
  refine ⟨z ∘ φ,d,⟨⟨S.subseq hφ.tendsto_atTop,e,p,q,d x,fun i ↦ hd (φ i),
    Scaled.one.mpr ((hd'.tendsto _).comp (S.seq.comp hφ.tendsto_atTop)),ht.fst,
    ht.snd.fst,ht.snd.snd,?_⟩⟩⟩
  exact tendsto_nhds_unique ((ht.fst.add ht.snd.fst.abs).add ht.snd.snd.abs)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (h (φ n)).symm))

theorem only_pure (H : Shape J h x C) (hl : J.l x = J.g x) (hm : J.m x ^ 2 ≠ J.g x ^ 2)
    (hcrit : J.w₁ h x = 0 → J.w₂ h x = 0 → δ J.t h x ≠ 0)
    (hn : C = 0 → J.w₁ h x ≠ 0 ∨ J.w₂ h x ≠ 0) :
    C = 0 ∧ J.g x = 0 ∧ ((J.w₁ h x ≠ 0 ∧ J.w₂ h x = 0) ∨
      (J.w₁ h x = 0 ∧ J.w₂ h x ≠ 0)) := by
  obtain ⟨_,_,⟨R⟩⟩ := S.select
  exact R.exceptional H hl hm hcrit hn

end Vanishing
end Frame
end Layer

end RobustWave
