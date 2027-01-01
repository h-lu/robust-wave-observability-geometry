module

public import Solution.EndpointBranch

/-! Differentiate the geodesic kinetic energy, using the frozen Christoffel symbols. -/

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


section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem affine_rate (x v : E) : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
  simpa only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const v)

theorem along {f : E → F} {x : E} (hf : SmAt f x) (v : E) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 := by
  have h := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [show x = x + (0:ℝ) • v by simp] at h
  simpa [Function.comp_def] using h.comp_hasDerivAt 0 (affine_rate x v)
end

def kinetic (B : Body d X) (p : X) (a : Phase d) := gForm B p a.1 a.2 a.2 / 2

variable {a : Phase d} (hB : Admissible B)
include hB
theorem kinetic_reg (ha : a.1 ∈ (chartAt (Vec d) p).target) : SmAt (kinetic B p) a :=
  ((((hB.form_smooth ha).comp a contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply
    contDiffAt_snd).div_const _

variable [IsManifold (Iₑ d) ∞ X]

set_option synthInstance.maxHeartbeats 60000 in
theorem pairing_rate {P V W : ℝ → Vec d} (hP : HasDerivAt P u t)
    (hV : HasDerivAt V v t) (hW : HasDerivAt W w t)
    (hp : P t ∈ (chartAt (Vec d) p).target) :
    HasDerivAt (fun s ↦ gForm B p (P s) (V s) (W s))
      (gForm B p (P t) (gamma B p (P t) u (V t) + v) (W t) +
       gForm B p (P t) (V t) (gamma B p (P t) u (W t) + w)) t := by
  have hd := ((hB.form_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have hh₀ : HasDerivAt (fun s ↦ gForm B p (P s)) (fderiv ℝ (gForm B p) (P t) u) t :=
    hd.comp_hasDerivAt t hP
  have hh₁ := hh₀.clm_apply hV
  have hh := hh₁.clm_apply hW
  simp only [add_apply,hB.compatible hp] at hh
  convert hh using 1
  simp only [map_add,add_apply]
  rw [gForm_symm B p (P t) (gamma B p (P t) u (W t))]
  ring

theorem kinetic_df (ha : a.1 ∈ (chartAt (Vec d) p).target) (c : Phase d) :
    fderiv ℝ (kinetic B p) a c =
      gForm B p a.1 a.2 (gamma B p a.1 c.1 a.2 + c.2) := by
  have hd := affine_rate a c
  have he := (pairing_rate hB hd.fst hd.snd hd.snd (p:=p) (by simpa using ha)).div_const 2
  have e := (along (kinetic_reg hB ha) c).unique he
  simp only [zero_smul,add_zero] at e
  rw [e,gForm_symm B p a.1 _ a.2]
  ring

theorem no_loss (ha : a.1 ∈ (chartAt (Vec d) p).target) :
    fderiv ℝ (kinetic B p) a (spray B p a) = 0 := by
  simp [kinetic_df hB ha,spray]

end Rays

end RobustWave
