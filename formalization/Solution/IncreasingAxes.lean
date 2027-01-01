module

public import Solution.FarRange

/-! Existence of the increasing comparison axes with arbitrary spatial localization and input time clearance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}

namespace Axes
variable {P : Axes}


variable {b₁ η : ℝ}

theorem far_exists (C t : ℝ) (ht : t < b₁) (hη : 0 < η) :
    ∃ b > (0:ℝ), ∃ P : Axes, P.Smooth ∧ ∀ s ∈ Icc (-b) (t+b), P.FarAt C b₁ η s := by
  let b := (b₁-t)/4
  have hb : 0 < b := div_pos (sub_pos.mpr ht) (by norm_num)
  have hb' : t+3*b < b₁ := by unfold b; linarith
  obtain ⟨K,hK⟩ := exists_gt (max (max 1 (4*C)) (4/b))
  have hk₁ : 1 < K := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hK)
  have hk : 0 < K := zero_lt_one.trans hk₁
  have hk' : 4*C < K^2 := ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hK)).trans
    (by nlinarith)
  have h₁ : 4 < K*b := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hK)
  obtain ⟨r,h,hw,hr⟩ := ((far_base t hb hk hk' h₁).and
    ((small_width t K hb hη).and self_mem_nhdsWithin)).exists
  obtain ⟨A,hp,hA⟩ := ((far_ready hb hr h).and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨e,he⟩ := (far_range hb hk hr hb' h hp hw).exists
  exact ⟨b,hb,far b K r A e,far_smooth _ _ _ _ hA,he⟩

end Axes

end Profile

end RobustWave
