module

public import Solution.VectorStart

/-! Exact free threshold of Theorem 1.2, including equality. Passage to every frozen weak solution is through trajectory approximation and the full-volume weak estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}

variable {n : ℕ} {w : ℝ × Vec d → Vec n} {v₀ : ℝ → (Vec d → Vec n) → ℝ}

namespace Cut
variable (C : Cut Ω K b)

theorem weak_start (hΩ : SmoothDomain Ω) {A : ℝ} (h : C.ScalarControl A)
    (hw : Weak (flat Ω) b 0 w v₀) :
    l2 C.start w ≤ Real.sqrt A * l2 (ob Ω K b) w := by
  obtain ⟨f,hf,hg⟩ := Lorentz.limit_weak hΩ.admissible (zero_inBall le_rfl) le_rfl hw
  have he := le_of_tendsto_of_tendsto' (hf (C.early ×ˢ (flat Ω).D))
    ((hg (J b ×ˢ (Ω \ K))).const_mul A)
    (fun j ↦ C.smooth_start hΩ h (f j).reg)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _ _))
  rw [mul_pow,Real.sq_sqrt h.1.le]
  exact he

include C in
theorem free (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hb : 0 < b) (n : ℕ) : Free (flat Ω) b (Ω \ K) n := by
  have hs : -b ∈ J b := ⟨le_rfl,by linarith⟩
  have hst : -b < -b+C.δ := lt_add_of_pos_right _ C.pos
  have ht : -b+C.δ ∈ J b := C.early_sub (right_mem_Icc.mpr hst.le)
  obtain ⟨L,hL,hl⟩ := hΩ.admissible.full_estimates hs ht hst
  obtain ⟨A,hA⟩ := C.scalar_control hΩ hK hk
  have hp := upperCost_pos hL 0
  refine ⟨upperCost L 0 * Real.sqrt A,mul_pos hp (Real.sqrt_pos.mpr hA.1),?_⟩
  intro w v hw
  rw [mul_assoc]
  exact ((hl 0 le_rfl n 0 (zero_inBall le_rfl)).1 _ _ hw (-b) hs).trans
    (mul_le_mul_of_nonneg_left (C.weak_start hΩ hA hw) hp.le)

end Cut

theorem free_of_diam_lt (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hi : K.Nonempty) (hb : 0 < b) (ht : Metric.diam K < fullTime b) (n : ℕ) :
    Free (flat Ω) b (Ω \ K) n := by
  obtain ⟨C⟩ := cut_exists hΩ.2.1 hK hk hi ht
  exact C.free hΩ hK hk hb n

theorem free_iff (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b) (hn : 0 < n) :
    Free (flat Ω) b (Ω \ K) n ↔ Metric.diam K < fullTime b :=
  ⟨Beam.diam_lt hΩ hK hk hc hi hb hn,
    fun ht ↦ free_of_diam_lt hΩ hK hk (hi.mono interior_subset) hb ht n⟩

end Aperture

end RobustWave
