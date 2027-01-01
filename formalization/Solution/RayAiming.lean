module

public import Solution.DirectSign

/-! A smooth choice of launch parameter realizing any nearby unit velocity at a moving spatial point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

variable {a a₀ c : Phase d} {z : View d} {ρ : Vec d → ℝ}
open scoped Classical
variable {l : Vec d →L[ℝ] ℝ} {σ : ℝ}

namespace Optics
variable {ξ : Vec d} {u₀ : Vec d}
namespace Lens
variable (L : Lens B p x v ρ σ) {b : BundleRay d} {j : Lane d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include L hB


def polar (a : Phase d) :=
  Real.sqrt (gForm B p x a.2 a.2) • L.velocity (a.2,a.1)

def aim := Classical.epsilon (Undo L.polar x v)

theorem polar_base (hh : Direct B p x v ρ σ) : (fun w ↦ L.polar (x,w)) =ᶠ[𝓝 v] id := by
  filter_upwards [L.direct_base hB hh,eventually_ne_nhds L.ok.nonzero] with w hw hn
  exact (congr_arg (Real.sqrt (gForm B p x w w) • ·) hw).trans
    (smul_inv_smul₀ (Real.sqrt_pos.mpr (gForm_pos B L.ok.center hn)).ne' _)

theorem polar_reg : ∀ᶠ a in 𝓝 (x,v), SmAt L.polar a := by
  have ht : Tendsto Prod.swap (𝓝 (x,v)) (𝓝 (v,x)) :=
    continuousAt_snd.prodMk_nhds continuousAt_fst
  filter_upwards [ht.eventually (L.regular hB),continuousAt_snd.eventually_ne L.ok.nonzero]
    with a ha hn
  have hs : SmAt (fun a : Phase d ↦ gForm B p x a.2 a.2) a :=
    ((gForm B p x).contDiff.contDiffAt.comp a contDiffAt_snd).clm_apply contDiffAt_snd
  exact (hs.sqrt (gForm_pos B L.ok.center hn).ne').smul
    (ha.2.1.comp a (f:=Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))

theorem aim_inverse (hh : Direct B p x v ρ σ) : Undo L.polar x v L.aim := by
  apply Classical.epsilon_spec
  apply undo_exists (L.polar_reg hB)
  have he := (L.polar_base hB hh).fderiv_eq (𝕜:=ℝ)
  have hv (w : Vec d) : fderiv ℝ L.polar (x,v) (0,w) = w := by
    rw [←slice_diff (L.polar_reg hB).self_of_nhds,he,fderiv_id]
    rfl
  simp only [hv]
  exact Function.bijective_id

theorem aim_base (hh : Direct B p x v ρ σ) : L.aim (x,v) = v := by
  have he : L.polar (x,v) = v := (L.polar_base hB hh).eq_of_nhds
  simpa only [he] using (L.aim_inverse hB hh).eq

theorem aim_near (hh : Direct B p x v ρ σ) :
    ∀ᶠ a in 𝓝 (x,v), SmAt L.aim a ∧
      (gForm B p a.1 a.2 a.2 = 1 → L.velocity (L.aim a,a.1) = a.2) := by
  have he : L.polar (x,v) = v := (L.polar_base hB hh).eq_of_nhds
  have hr := (L.aim_inverse hB hh).right
  rw [he] at hr
  have ht : Tendsto (fun a : Phase d ↦ (L.aim a,a.1)) (𝓝 (x,v)) (𝓝 (v,x)) :=
    (show Tendsto L.aim (𝓝 (x,v)) (𝓝 v) by
      simpa only [L.aim_base hB hh] using hr.self_of_nhds.1.continuousAt.tendsto).prodMk_nhds continuousAt_fst.tendsto
  filter_upwards [hr,ht.eventually (L.regular hB)] with a ha hu
  refine ⟨ha.1,fun hn ↦ ?_⟩
  rw [←ha.2] at hn ⊢
  let s := Real.sqrt (gForm B p x (L.aim a) (L.aim a))
  change gForm B p a.1 (s • L.velocity (L.aim a,a.1)) (s • L.velocity (L.aim a,a.1)) = 1 at hn
  rw [map_smul (gForm B p a.1),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,hu.2.2,mul_one,←sq] at hn
  have hh' : s = 1 := by
    have := Real.sqrt_sq (show 0 ≤ s from Real.sqrt_nonneg _)
    rw [hn,Real.sqrt_one] at this
    exact this.symm
  exact (show L.velocity (L.aim a,a.1) = s • L.velocity (L.aim a,a.1) by rw [hh',one_smul])

end Lens

end Optics

end Rays

end RobustWave
