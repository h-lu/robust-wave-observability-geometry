module

public import Solution.BeamEstimate

/-! The free displacement estimate implies the strict diameter condition, including failure at equality by shortening. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Beam
open Layer Layers Metric Real
local notation "Sm" => ContDiff ℝ ∞
variable {d n : ℕ} {i : Fin n} {Ω K : Set (Vec d)} {e c x : Vec d}
  {b a t s : ℝ} {z : ℝ × Vec d} {φ : Vec d → ℝ} {χ f g : ℝ × Vec d → ℝ}

variable {C : ℝ}

theorem two_waves (hΩ : SmoothDomain Ω) (hf : Sm f) (e : Vec d) (b s : ℝ) (hs : 0 < s) :
    s * l2 (flat Ω).vol (fun y ↦ f (-b,y)) ≤
      l2 (flat Ω).vol (fun y ↦ packet e s 0 f (-b,y)) +
      l2 (flat Ω).vol (fun y ↦ packet e s (π/2) f (-b,y)) := by
  let μ := (flat Ω).vol
  let q (a : ℝ) (y : Vec d) := packet e s a f (-b,y)
  have hm (a : ℝ) : MemLp (q a) 2 μ := hΩ.volumeFacts.memLp
    ((packet_reg e s a hf).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn 2
  have hu : MemLp (fun y ↦ f (-b,y)) 2 μ :=
    hΩ.volumeFacts.memLp (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn 2
  have hs' := l2_smul hu s
  rw [abs_of_pos hs] at hs'
  change s * l2 μ (fun y ↦ f (-b,y)) ≤ l2 μ (q 0) + l2 μ (q (π/2))
  rw [← hs',← l2_norm (hm 0),← l2_norm (hm (π/2))]
  apply le_trans _ (l2_triangle (hm 0).norm (hm (π/2)).norm)
  refine ENNReal.toReal_mono ((hm 0).norm.add (hm (π/2)).norm).eLpNorm_ne_top
    (eLpNorm_mono_ae (hu.const_smul s).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_))
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (q 0 x)) (abs_nonneg (q (π/2) x))),packet_recover e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem not_free (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b)
    (ht : fullTime b < diam K) (hn : 0 < n) : ¬Free (flat Ω) b (Ω \ K) n := by
  rintro ⟨C,hC,h⟩
  obtain ⟨c,e,φ,χ,H⟩ := tube hc hi hb ht
  let f := amplitude b c e φ
  have hf : Sm f := amp_reg _ _ _ H.bump
  have hp : 0 < l2 (flat Ω).vol (fun y ↦ f (-b,y)) := by
    have hh : Continuous (fun y ↦ f (-b,y)) := hf.continuous.comp
      (continuous_const.prodMk continuous_id)
    refine (l2_nonneg _ _).lt_of_ne fun hz ↦ ?_
    have h₁ := hΩ.admissible.eqOn_of_l2_zero hh (hΩ.volumeFacts.memLp hh.continuousOn 2)
      hz.symm (show c ∈ (flat Ω).D from subset_closure (hk (interior_subset H.start)))
    simp [f,amplitude,offset,track,H.value] at h₁
  let E := C * (trialScale hΩ.admissible b 0 n * l2 (slab (flat Ω).vol b) (defect b c e φ))
  obtain ⟨s,hs⟩ := exists_gt (max 0 ((E+E) / l2 (flat Ω).vol (fun y ↦ f (-b,y))))
  obtain ⟨hs₁,hs₂⟩ := max_lt_iff.mp hs
  have hu := H.uniform hΩ hK hk hb ⟨0,hn⟩ hC h s
  exact ((div_lt_iff₀ hp).mp hs₂).not_ge ((two_waves hΩ hf e b s hs₁).trans
    (add_le_add (hu 0) (hu (π/2))))

theorem diam_lt (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b)
    (hn : 0 < n) (h : Free (flat Ω) b (Ω \ K) n) : diam K < fullTime b := by
  obtain ⟨a,ha,he⟩ := h.shorten hΩ.admissible
    (fun _ hx ↦ subset_closure hx.1) hb
  exact lt_of_le_of_lt (le_of_not_gt (fun h' ↦ not_free hΩ hK hk hc hi ha.1 h' hn he))
    (mul_lt_mul_of_pos_left ha.2 (by norm_num : (0:ℝ) < 2))

end Beam

end RobustWave
