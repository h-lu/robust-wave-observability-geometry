module

public import Solution.BeamModes

/-! Cutting the trial packets off inside the body and putting the scalar estimate in any one of the observed components. -/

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

variable {hΩ : SmoothDomain Ω}

def localized (χ : ℝ × Vec d → ℝ) (b : ℝ) (c e : Vec d) (φ : Vec d → ℝ) (s a : ℝ) :=
  χ * packet e s a (amplitude b c e φ)

variable (H : Tube K b c e φ χ)
include H

theorem Tube.smooth (s a : ℝ) : Sm (localized χ b c e φ s a) :=
  H.reg.mul (packet_reg _ _ _ (amp_reg _ _ _ H.bump))

theorem Tube.support (s a : ℝ) :
    tsupport (localized χ b c e φ s a) ⊆ univ ×ˢ interior K := by
  refine (closure_mono ?_).trans H.supp
  intro z hz he
  apply hz
  simp [localized,he]

theorem Tube.local_eq (s a : ℝ) (hz : z.1 ∈ J b) :
    localized χ b c e φ s a =ᶠ[𝓝 z] packet e s a (amplitude b c e φ) := by
  by_cases h : offset b c e z ∈ tsupport φ
  · filter_upwards [H.near z hz h] with y hy
    simp [localized,hy]
  obtain ⟨h₁,h₂⟩ := amp_off b c e H.bump h
  filter_upwards [h₁,h₂] with y hy hy'
  simp [localized,packet,hy,hy']

theorem Tube.residual (s a : ℝ) (hz : z.1 ∈ J b) :
    |scalarBox (localized χ b c e φ s a) z| ≤ |scalarBox (correct (amplitude b c e φ)) z| := by
  have he := H.local_eq s a hz
  have h₀ : localized χ b c e φ s a + -packet e s a (amplitude b c e φ) =ᶠ[𝓝 z] 0 := by
    filter_upwards [he] with y hy
    rw [Pi.add_apply,Pi.neg_apply,hy,add_neg_cancel,Pi.zero_apply]
  have hf := packet_reg e s a (amp_reg b c e H.bump)
  have hg := H.smooth s a
  have hh := scalar_zero (f := localized χ b c e φ s a + -packet e s a (amplitude b c e φ))
    (hg.add hf.neg) h₀
  have hneg : scalarBox (-packet e s a (amplitude b c e φ)) z =
      -scalarBox (packet e s a (amplitude b c e φ)) z := by
    simp only [scalar_formula (show Sm (-packet e s a (amplitude b c e φ)) from hf.neg),
      scalar_formula hf,δ₂,δ_neg,Pi.neg_apply,Finset.sum_neg_distrib]
    ring
  rw [plus_box hg (show Sm (-packet e s a (amplitude b c e φ)) from hf.neg),hneg,← sub_eq_add_neg,sub_eq_zero] at hh
  rw [hh,packet_box b c H.unit H.bump,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem Tube.at_start (s a : ℝ) (hb : 0 < b) (x : Vec d) :
    localized χ b c e φ s a (-b,x) = packet e s a (amplitude b c e φ) (-b,x) :=
  (H.local_eq (z := (-b,x)) s a ⟨le_rfl,by linarith⟩).eq_of_nhds

omit H

def toLine (i : Fin n) : ℝ →L[ℝ] Vec n := ContinuousLinearMap.toSpanSingleton ℝ (axis i)

theorem toLine_norm (i : Fin n) (a : ℝ) : ‖toLine i a‖ = |a| := by
  change ‖a • axis i‖ = _
  simp [norm_smul,axis]

theorem wave_line (Ω : Set (Vec d)) (i : Fin n) (hf : Sm f) (z : ℝ × Vec d) :
    residual (flat Ω) (0 : Potential (Vec d) n) (toLine i ∘ f) z =
      toLine i (-scalarBox f z) := by
  have hm := scalar_mreg hf
  have hl : spaceLap (flat Ω) (toLine i ∘ f) z =
      toLine i (lap (flat Ω) (fun y ↦ f (z.1,y)) z.2) := lap_map _ _ (space_reg hm z.1 z.2)
  have hv : Sm (fun y ↦ f (z.1,y)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have ht : dt (dt f) z = δ₂ (1:ℝ) 1 (fun t ↦ f (t,z.2)) z.1 := rfl
  change (0 : Vec n) - -waveOp (flat Ω) (toLine i ∘ f) z = _
  rw [zero_sub,neg_neg,waveOp,hl,scalar_lap Ω hv,dt_map _ hm,dt_map _ (dt_reg hm),
    Function.comp_apply,ht,← map_sub,scalarBox,neg_sub]

theorem to_traj (hΩ : SmoothDomain Ω) (hk : K ⊆ Ω) (i : Fin n)
    (hf : Sm f) (hs : tsupport f ⊆ univ ×ˢ interior K) :
    ∃ u : Traj hΩ.admissible n, u.field = toLine i ∘ f ∧
      tsupport u.field ⊆ univ ×ˢ interior K := by
  have he : tsupport (toLine i ∘ f) ⊆ tsupport f := by
    apply closure_mono
    intro z hz hz'
    exact hz (by rw [Function.comp_apply,hz',map_zero])
  have ht := he.trans hs
  have hm := (toLine i).contDiff.contMDiff.comp (scalar_mreg hf)
  have hwall : ∀ t, ∀ x ∈ frontier (flat Ω).D, (toLine i ∘ f) (t,x) = 0 := by
    intro t x hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx.2
      (interior_maximal subset_closure hΩ.2.1 (hk (interior_subset (ht h).2)))
  exact ⟨⟨_,hm,hwall⟩,rfl,ht⟩

end Beam

end RobustWave
