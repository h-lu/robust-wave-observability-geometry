module

public import Solution.BeamBox

/-! Transported amplitude and one lower order corrector. The forcing of the resulting real packets stays bounded as the frequency increases. -/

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

def amplitude (b : ℝ) (c e : Vec d) (φ : Vec d → ℝ) := φ ∘ offset b c e
def correct (f : ℝ × Vec d → ℝ) := (fun z ↦ (-1/2 : ℝ) * z.1) * scalarBox f

theorem correct_reg (hf : Sm f) : Sm (correct f) :=
  (contDiff_const.mul contDiff_fst).mul (scalar_reg hf)

theorem offset_reg (b : ℝ) (c e : Vec d) : Sm (offset b c e) := by
  unfold offset track
  fun_prop

theorem offset_carries (b : ℝ) (c e : Vec d) (v : ℝ × Vec d) :
    Carries (offset b c e) v (v.2-v.1 • e) := by
  refine ⟨offset_reg b c e,fun z ↦ ?_⟩
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub
    ((((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const b).smul_const e).const_add c)
  exact DFunLike.congr_fun h.fderiv v

theorem amp_reg (b : ℝ) (c e : Vec d) (hφ : Sm φ) : Sm (amplitude b c e φ) :=
  hφ.comp (offset_reg b c e)

theorem amp_deriv (b : ℝ) (c e : Vec d) (hφ : Sm φ) :
    δ (1,e) (amplitude b c e φ) = 0 := by
  funext z
  have h := (offset_carries b c e (1,e)).first (y := z)
    (hφ.differentiable (by simp) _)
  simpa [amplitude] using h

theorem amp_box (b : ℝ) (c e : Vec d) (hφ : Sm φ) :
    scalarBox (amplitude b c e φ) =
      amplitude b c e ((∑ j : Fin d, δ₂ (axis j) (axis j) φ) - δ₂ (-e) (-e) φ) := by
  funext z
  rw [scalar_formula (amp_reg _ _ _ hφ)]
  simp only [amplitude,(offset_carries _ _ _ _).second hφ.contDiffAt,zero_smul,sub_zero,
    one_smul,zero_sub,Function.comp_apply,Pi.sub_apply,Finset.sum_apply]

theorem correction_deriv (b : ℝ) (c e : Vec d) (hφ : Sm φ) (z : ℝ × Vec d) :
    2 * δ (1,e) (correct (amplitude b c e φ)) z = - scalarBox (amplitude b c e φ) z := by
  let u (z : ℝ × Vec d) := (-1/2:ℝ)*z.1
  have hu : Sm u := contDiff_const.mul contDiff_fst
  have he : δ (1,e) u z = -1/2 := by
    unfold δ u
    rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (-1/2)).fderiv]
    simp
  have h : δ (1,e) (scalarBox (amplitude b c e φ)) = 0 := by
    rw [amp_box b c e hφ]
    apply amp_deriv
    rw [show (∑ j : Fin d, δ₂ (axis j) (axis j) φ) = (fun x ↦ ∑ j : Fin d, δ₂ (axis j) (axis j) φ x) by
      ext x; simp]
    exact (ContDiff.sum fun _ _ ↦ δ₂_reg hφ _ _).sub (δ₂_reg hφ _ _)
  rw [correct,δ_mul hu (scalar_reg (amp_reg _ _ _ hφ)),h,mul_zero,zero_add,Pi.mul_apply,he]
  ring

theorem amp_off (b : ℝ) (c e : Vec d) (hφ : Sm φ) (h : offset b c e z ∉ tsupport φ) :
    amplitude b c e φ =ᶠ[𝓝 z] 0 ∧ correct (amplitude b c e φ) =ᶠ[𝓝 z] 0 := by
  have he : amplitude b c e φ =ᶠ[𝓝 z] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto ((offset_reg b c e).continuous.tendsto z)
  refine ⟨he,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  rw [correct,Pi.mul_apply,scalar_zero (amp_reg _ _ _ hφ) hy,mul_zero]
  rfl

end Beam

end RobustWave
