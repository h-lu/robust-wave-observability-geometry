module

public import Solution.BeamTest

/-! A free observation estimate controls initial displacement of every interior trial field by the unobserved forcing error. -/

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

theorem exterior_relopen (hΩ : SmoothDomain Ω) (hK : IsCompact K) (b : ℝ) :
    RelOpen (J b ×ˢ (flat Ω).D) (J b ×ˢ (Ω \ K)) := by
  refine ⟨univ ×ˢ (Ω \ K),isOpen_univ.prod (hΩ.2.1.sdiff hK.isClosed),?_⟩
  ext z
  exact ⟨fun hz ↦ ⟨⟨hz.1,subset_closure hz.2.1⟩,mem_univ _,hz.2⟩,
    fun hz ↦ ⟨hz.1.1,hz.2.2⟩⟩

theorem packet_control (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hb : 0 < b) (i : Fin n) (hC : 0 < C)
    (he : XEstimate (flat Ω) b (J b ×ˢ (Ω \ K)) (0 : Potential (Vec d) n) C)
    (hf : Sm f) (hs : tsupport f ⊆ univ ×ˢ interior K)
    (hg : Continuous g) (hh : ∀ z : ℝ × Vec d, z.1 ∈ J b → |scalarBox f z| ≤ |g z|) :
    l2 (flat Ω).vol (fun y ↦ f (-b,y)) ≤
      C * (trialScale hΩ.admissible b 0 n * l2 (slab (flat Ω).vol b) g) := by
  obtain ⟨v,hv,ht⟩ := to_traj hΩ hk i hf hs
  have hi : interior K ⊆ interior (flat Ω).D :=
    interior_mono (hk.trans subset_closure)
  have hd : Disjoint (J b ×ˢ (Ω \ K)) (J b ×ˢ interior K) :=
    disjoint_left.mpr fun _ h h' ↦ h.2.2 (interior_subset h'.2)
  have ho := v.off_of_support ht hi (exterior_relopen hΩ hK b) hd
  have hv0 : InBall (flat Ω) b 0 (0 : Potential (Vec d) n) := zero_inBall le_rfl
  obtain ⟨u,p,q,k,hu,_,he',hu'⟩ := ho.exact_wave ∅ hv0 hb le_rfl
  have hv' : l2 (flat Ω).vol (fun y ↦ v.field (-b,y)) =
      l2 (flat Ω).vol (fun y ↦ f (-b,y)) := by
    have hm : MemLp (fun y ↦ f (-b,y)) 2 (flat Ω).vol := hΩ.volumeFacts.memLp
      (hf.continuous.comp ((continuous_const (y := -b)).prodMk continuous_id)).continuousOn 2
    rw [← l2_norm ((hΩ.admissible.cont_path v.reg.continuous b).slice
      (left_mem_Icc.mpr (by linarith))),← l2_norm hm,hv]
    simp only [Function.comp_apply,toLine_norm,Real.norm_eq_abs]
  rw [← hv',← he']
  refine (initial_le_xNorm _ _ _ _).trans ((he _ _ (hu.weak hΩ.volumeFacts)).trans
    (mul_le_mul_of_nonneg_left ((energyReadout_displacement (flat Ω) _ _ _ _ _ _ _).trans
      (hu'.trans (mul_le_mul_of_nonneg_left ?_
        (trialScale_nonneg _ _ le_rfl _)))) hC.le))
  have := hΩ.volumeFacts.finite
  have hm := (hΩ.admissible.cont_path hg b).1
  have hr := hv0.residual_mem v
  refine ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_ae hr.aestronglyMeasurable ?_)
  have ha : ∀ᵐ z ∂slab (flat Ω).vol b, z.1 ∈ J b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ha] with z hz
  rw [hv,wave_line Ω i hf,toLine_norm,abs_neg,Real.norm_eq_abs]
  exact hh z hz

def defect (b : ℝ) (c e : Vec d) (φ : Vec d → ℝ) :=
  scalarBox (correct (amplitude b c e φ))

theorem Tube.uniform (H : Tube K b c e φ χ) (hΩ : SmoothDomain Ω)
    (hK : IsCompact K) (hk : K ⊆ Ω) (hb : 0 < b) (i : Fin n) (hC : 0 < C)
    (he : XEstimate (flat Ω) b (J b ×ˢ (Ω \ K)) (0 : Potential (Vec d) n) C)
    (s a : ℝ) :
    l2 (flat Ω).vol (fun y ↦ packet e s a (amplitude b c e φ) (-b,y)) ≤
      C * (trialScale hΩ.admissible b 0 n * l2 (slab (flat Ω).vol b) (defect b c e φ)) := by
  have hc : Continuous (defect b c e φ) :=
    (scalar_reg (correct_reg (amp_reg _ _ _ H.bump))).continuous
  have h := packet_control hΩ hK hk hb i hC he (H.smooth s a) (H.support s a) hc
    (fun _ hz ↦ H.residual s a hz)
  simpa only [H.at_start s a hb] using h

end Beam

end RobustWave
