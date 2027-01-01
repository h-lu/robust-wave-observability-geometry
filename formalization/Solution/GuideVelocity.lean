module

public import Solution.GuideRange

/-! The shrinking cone gives the prescribed velocity and small drift at the center. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
open Measurement
variable (U : Ortho.Basis B C.p C.o.2 C.ρ)
open Select (Pencil RayIndex ToneIndex ColumnIndex)
namespace Guide
variable {C U} (G : C.Guide U) {k m : ℝ} {i : ColumnIndex d} {j : RayIndex d} {w₀ : Bool}


def shot (w : Bool) (i : ColumnIndex d) (a : Setup d) := G.beam w a.z a.k a.m i

theorem aperture_eq (hk : 2 ≤ k) : aperture k = k⁻¹ ^ 2 := by
  rw [aperture,max_eq_right hk]

theorem ray_limit (j : RayIndex d) :
    Tendsto (fun a ↦ G.ray a.z a.k j) (near C) (𝓝 (G.dir C.o)) := by
  apply tendsto_of_tendsto_of_dist (G.cont.tendsto.comp (tend C))
  have ht := (tendsto_const_nhds (x:=(48:ℝ))).mul ((tendsto_inv_atTop_zero.comp
    (large C)).pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) _ ht
  filter_upwards [admissible C] with a ha
  dsimp only [Function.comp_apply]
  rw [dist_comm,←show aperture a.k = (a.k)⁻¹ ^ 2 from aperture_eq ha.1]
  exact (G.pencil a.z a.k).ray_dist j

theorem input_limit (j : RayIndex d) :
    Tendsto (fun a ↦ (a.z.2,U.F a.z.2 (G.ray a.z a.k j)))
      (near C) (𝓝 (C.o.2,C.v)) := by
  have ht := ((U.reg.continuous.comp continuous_fst).clm_apply continuous_snd).continuousAt.tendsto.comp
    ((tend C).snd_nhds.prodMk_nhds (G.ray_limit j))
  dsimp only [Function.comp_apply] at ht
  rw [G.atOrigin] at ht
  exact (tend C).snd_nhds.prodMk_nhds ht

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem label_limit (j : RayIndex d) :
    Tendsto (fun a ↦ G.label a.z a.k j) (near C) (𝓝 C.v) := by
  have ht := (C.L.aim_near hB C.sign).self_of_nhds.1.continuousAt.tendsto
  rw [C.L.aim_base hB C.sign] at ht
  exact ht.comp (G.input_limit j)

theorem paired (w : Bool) (i : ColumnIndex d) :
    Tendsto (fun a ↦ ((G.shot w i a).ξ,a.z)) (near C) (𝓝 (C.v,C.o)) :=
  (G.label_limit hB i.1.1).prodMk_nhds (tend C)

theorem velocity (j : RayIndex d) : ∀ᶠ a in near C,
    C.L.velocity (G.label a.z a.k j,a.z.2) = U.F a.z.2 (G.ray a.z a.k j) := by
  filter_upwards [(G.input_limit j).eventually (C.L.aim_near hB C.sign),
    (tend C).snd_nhds.eventually U.metric] with a ha hu
  apply ha.2
  rw [hu.1,real_inner_self_eq_norm_sq,ray,(G.pencil _ _).ray_unit,one_pow]

theorem drift (j : RayIndex d) : ∀ᶠ a in near C,
    |C.drift (G.label a.z a.k j,a.z)| ≤ a.k⁻¹ := by
  have hl := ((C.smooth.continuous_fderiv (by simp)).tendsto _).comp (tend C)
  have hu := (U.reg.continuous.tendsto _).comp (tend C).snd_nhds
  have hm := ((hl.norm.mul hu.norm).mul (tendsto_const_nhds (x:=(48:ℝ)))).mul
    (tendsto_inv_atTop_zero.comp (large C))
  rw [mul_zero] at hm
  filter_upwards [G.velocity hB j,(tend C).eventually G.light,
    hm.eventually (gt_mem_nhds (zero_lt_one' ℝ)),admissible C] with a ha he hh hk
  let L := fderiv ℝ C.F a.z
  let F := U.F a.z.2
  have hp : 0 < a.k := by linarith [hk.1]
  rw [Scene.drift]; dsimp only
  rw [ha,nullV,←sub_zero (fderiv ℝ C.F _ _),←he,←map_sub,Prod.mk_sub_mk,sub_self,←map_sub]
  have hv := L.le_opNorm ((0,F (G.ray a.z a.k j-G.dir a.z)) : Site d)
  rw [Real.norm_eq_abs,Prod.norm_def] at hv
  dsimp only at hv
  rw [norm_zero,max_eq_right (norm_nonneg _)] at hv
  apply hv.trans
  have hw : ‖G.ray a.z a.k j-G.dir a.z‖ ≤ 48*(a.k⁻¹ ^ 2) := by
    rw [←dist_eq_norm,←aperture_eq hk.1]; exact (G.pencil a.z a.k).ray_dist j
  apply (mul_le_mul_of_nonneg_left ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw
    (norm_nonneg _))) (norm_nonneg _)).trans
  change ‖L‖*‖F‖*48*a.k⁻¹ < 1 at hh
  linarith only [mul_le_mul_of_nonneg_right hh.le (inv_nonneg.mpr hp.le)]

end Guide
end Scene

end Rays

end RobustWave
