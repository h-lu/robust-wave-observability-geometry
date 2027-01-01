module

public import Solution.Statement

/-! Extended-real thresholds and the distinction between one fixed bound and all bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {W : Set X} {b M : ℝ}

theorem beta_ge_of_not_static (hb : 0 < b) (h : ¬Static B b W) :
    ENNReal.ofReal b ≤ beta B W := le_sSup (mem_image_of_mem _ ⟨hb,h⟩)

theorem static_of_beta_lt (h : beta B W < ENNReal.ofReal b) : Static B b W := by
  have hb : 0 < b := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  by_contra hn
  exact h.not_ge (beta_ge_of_not_static hb hn)

theorem beta_le_of_static {r : ℝ} (h : ∀ t : ℝ, 0 < t → r < t → Static B t W) :
    beta B W ≤ ENNReal.ofReal r := by
  apply sSup_le
  rintro _ ⟨t,⟨ht,hn⟩,rfl⟩
  exact ENNReal.ofReal_le_ofReal (le_of_not_gt (hn ∘ h t ht))

theorem beta_finite_iff : beta B W < ⊤ ↔ ∀ᶠ t in atTop, Static B t W := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h.ne
    filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
    apply static_of_beta_lt
    exact hn.trans_le (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ht)
  · intro h
    obtain ⟨n,hn⟩ := eventually_atTop.1 h
    exact (beta_le_of_static (r := n) (fun t _ ht ↦ hn t ht.le)).trans_lt ENNReal.ofReal_lt_top

theorem exists_static_of_beta_finite (h : beta B W < ⊤) :
    ∃ b : ℝ, 0 < b ∧ Static B b W :=
  ((eventually_gt_atTop (0 : ℝ)).and (beta_finite_iff.mp h)).exists

end RobustWave
