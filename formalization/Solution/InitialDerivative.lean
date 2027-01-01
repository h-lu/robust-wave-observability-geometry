module

public import Solution.SprayForm

/-! Linearization of the exponential map at the zero section in the original chart. -/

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


theorem slice_df {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F}
    (hf : Sm f) (a c : E) (t : ℝ) :
    fderiv ℝ (fun x ↦ f (x,t)) a c = fderiv ℝ f (a,t) (c,0) := by
  have he := (hf.differentiable (by simp) (a,t)).hasFDerivAt.comp a
    ((hasFDerivAt_id (𝕜:=ℝ) a).prodMk (hasFDerivAt_const t a))
  exact DFunLike.congr_fun he.fderiv c

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


theorem base_valid (A : Flight B p x) (t : ℝ) : A.Valid ((x,0),t) := by
  unfold Valid pos
  rw [A.still]
  exact ⟨A.ok,A.motion.same _ (mem_singleton _)⟩

theorem pos_initial (A : Flight B p x) (a c : Phase d) :
    fderiv ℝ A.pos (a,0) (c,0) = c.1 := by
  rw [←slice_df A.pos_reg,tend_zero_pos]
  exact DFunLike.congr_fun (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).hasFDerivAt.fderiv c
where tend_zero_pos : (fun a ↦ A.pos (a,0)) = Prod.fst := funext A.pos_zero

theorem vel_initial (A : Flight B p x) (a c : Phase d) :
    fderiv ℝ A.vel (a,0) (c,0) = c.2 := by
  rw [←slice_df A.vel_reg,tend_zero_vel]
  exact DFunLike.congr_fun (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)).hasFDerivAt.fderiv c
where tend_zero_vel : (fun a ↦ A.vel (a,0)) = Prod.snd := funext A.vel_zero

variable [IsManifold (Iₑ d) ∞ X] (A : Flight B p x)

theorem vel_origin_const (hB : Admissible B) (c : Phase d) (t : ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ A.vel ((x,0),s) (c,0)) 0 t := by
  let f := fun z ↦ -gamma B p (A.pos z) (A.vel z) (A.vel z)
  have he : (fun z ↦ fderiv ℝ A.vel z (0,1)) =ᶠ[𝓝 ((x,0),t)] f :=
    (A.valid_open.eventually_mem (A.base_valid t)).mono fun _ hh ↦ Valid.vel_df hh
  have hf : fderiv ℝ f ((x,0),t) = 0 :=
    (acceleration_zero A.pos_reg.contDiffAt A.vel_reg.contDiffAt hB
      (A.base_valid t).1 (by simp [vel,A.still])).fderiv
  simpa only [hf,zero_apply] using commute A.vel_reg he c

theorem vel_origin (hB : Admissible B) (ht : 0 ≤ t) (c : Phase d) :
    fderiv ℝ A.vel ((x,0),t) (c,0) = c.2 := by
  simpa [A.vel_initial] using constant_rate ht (fun s _ ↦ A.vel_origin_const hB c s)

theorem pos_origin (hB : Admissible B) (ht : 0 ≤ t) (c : Phase d) :
    fderiv ℝ A.pos ((x,0),t) (c,0) = c.1 + t • c.2 := by
  rw [← A.pos_initial (x,0) c]
  apply constant_rate (f:=fun s ↦ fderiv ℝ A.pos ((x,0),s) (c,0)) ht
  intro s hs
  have h := (A.base_valid s).variation c
  rwa [A.vel_origin hB hs.1] at h

omit [IsManifold (Iₑ d) ∞ X] in
def endMap (a : Phase d) := (a.1,A.pos (a,1))

omit [IsManifold (Iₑ d) ∞ X] in
theorem end_reg : Sm A.endMap := contDiff_fst.prodMk
  (A.pos_reg.comp (contDiff_id.prodMk contDiff_const))

theorem end_df (hB : Admissible B) (c : Phase d) :
    fderiv ℝ A.endMap (x,0) c = (c.1,c.1+c.2) := by
  have h₁ := (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).hasFDerivAt (x:=(x,0))
  have h₂ : DifferentiableAt ℝ (fun a ↦ A.pos (a,1)) (x,0) :=
    (A.pos_reg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  change HasFDerivAt (fun a : Phase d ↦ a.1) (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) (x,0) at h₁
  unfold endMap
  rw [(h₁.prodMk h₂.hasFDerivAt).fderiv,ContinuousLinearMap.prod_apply,slice_df A.pos_reg,
    A.pos_origin hB zero_le_one,one_smul]
  rfl

end Flight

end Rays

end RobustWave
