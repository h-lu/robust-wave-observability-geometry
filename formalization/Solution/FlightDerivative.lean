module

public import Solution.ChartSpray

/-! Time and parameter derivatives commute within a smooth family of geodesics in the chart. -/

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


section Generic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f v : E × ℝ → F} {a : E}

theorem commute (hf : Sm f) (he : (fun z ↦ fderiv ℝ f z (0,1)) =ᶠ[𝓝 (a,t)] v) (c : E) :
    HasDerivAt (fun s ↦ fderiv ℝ f (a,s) (c,0)) (fderiv ℝ v (a,t) (c,0)) t := by
  have hr : ContDiffAt ℝ 2 f (a,t) := hf.contDiffAt.of_le (by simp)
  rw [←he.fderiv_eq,c2_second hr,hr.isSymmSndFDerivAt (by simp) |>.eq]
  exact (c2_direction hr (c,0)).comp_hasDerivAt t
    ((hasDerivAt_const t a).prodMk (hasDerivAt_id' t))

theorem constant_rate {f : ℝ → E} {c : E} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f c s) : f t = f 0 + t • c := by
  have hd (s) (hs : s ∈ Icc 0 t) : HasDerivAt (fun s : ℝ ↦ f s - s • c) 0 s := by
    simpa using (hf s hs).fun_sub ((hasDerivAt_id' s).smul_const c)
  have he := constant_of_has_deriv_right_zero (f:=fun s : ℝ ↦ f s - s • c)
    (fun s hs ↦ (hd _ hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd _ (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
  simpa [sub_eq_iff_eq_add] using he
end Generic
namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


theorem Valid.rate (h : A.Valid (a,t)) :
    HasDerivAt (fun s ↦ A.tr (a,s)) (spray B p (A.tr (a,t))) t := by
  rw [←h.2.eq_of_nhds]
  exact A.motion.rate a t

theorem Valid.point (h : A.Valid (a,t)) :
    HasDerivAt (fun s ↦ A.pos (a,s)) (A.vel (a,t)) t :=
  (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).hasFDerivAt.comp_hasDerivAt t h.rate

theorem Valid.speed (h : A.Valid (a,t)) :
    HasDerivAt (fun s ↦ A.vel (a,s))
      (-gamma B p (A.pos (a,t)) (A.vel (a,t)) (A.vel (a,t))) t :=
  (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)).hasFDerivAt.comp_hasDerivAt t h.rate

theorem Valid.pos_df (h : A.Valid z) :
    fderiv ℝ A.pos z (0,1) = A.vel z := by
  obtain ⟨a,t⟩ := z
  exact ((A.pos_reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t a).prodMk (hasDerivAt_id' t))).unique h.point

theorem Valid.vel_df (h : A.Valid z) :
    fderiv ℝ A.vel z (0,1) = -gamma B p (A.pos z) (A.vel z) (A.vel z) := by
  obtain ⟨a,t⟩ := z
  exact ((A.vel_reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t a).prodMk (hasDerivAt_id' t))).unique h.speed

theorem Valid.variation (h : A.Valid (a,t)) (c : Phase d) :
    HasDerivAt (fun s ↦ fderiv ℝ A.pos (a,s) (c,0)) (fderiv ℝ A.vel (a,t) (c,0)) t := by
  have he : (fun z ↦ fderiv ℝ A.pos z (0,1)) =ᶠ[𝓝 (a,t)] A.vel :=
    (A.valid_open.eventually_mem h).mono fun _ hh ↦ Valid.pos_df hh
  exact commute A.pos_reg he c

end Flight

end Rays

end RobustWave
