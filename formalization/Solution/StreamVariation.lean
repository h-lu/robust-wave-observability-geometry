module

public import Solution.SignedFlow

/-! First variation at short positive and negative travel, with no division by travel time. -/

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

namespace Stream
variable {A : Stream B p a₀}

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


theorem tr_df (A : Stream B p a₀) (z b : View d) :
    fderiv ℝ A.tr z b = (fderiv ℝ A.pos z b, fderiv ℝ A.vel z b) := by
  have h := (A.regular.differentiable (by simp) z).hasFDerivAt
  unfold pos vel
  rw [h.fst.fderiv,h.snd.fderiv]
  rfl


theorem pos_initial (A : Stream B p a₀) (a c : Phase d) :
    fderiv ℝ A.pos (a,0) (c,0) = c.1 := by
  rw [←slice_df A.pos_reg,tend_zero_pos]
  exact DFunLike.congr_fun (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).hasFDerivAt.fderiv c
where tend_zero_pos : (fun a ↦ A.pos (a,0)) = Prod.fst := funext A.pos_zero


def pairing (A : Stream B p a₀) (a c : Phase d) (s : ℝ) :=
  gForm B p (A.pos (a,s)) (A.vel (a,s)) (fderiv ℝ A.pos (a,s) (c,0))

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem conserve (A : Stream B p a₀) :
    ∀ᶠ z in 𝓝 (a₀,(0:ℝ)), kinetic B p (A.tr z) = kinetic B p z.1 := by
  filter_upwards [whole_segment A.near] with z hz
  rcases z with ⟨a,t⟩
  simpa only [initial] using
    (straight_constant (f:=fun s ↦ kinetic B p (A.tr (a,s))) (t:=t) fun s hs ↦ by
      have hv := hz s hs
      have hh := ((kinetic_reg (a:=A.tr (a,s)) hB hv.1).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s hv.rate
      rwa [no_loss hB hv.1] at hh)

theorem pairing_rate (A : Stream B p a₀) :
    ∀ᶠ z in 𝓝 (a₀,(0:ℝ)), ∀ c : Phase d,
      HasDerivAt (A.pairing z.1 c) (fderiv ℝ (kinetic B p) z.1 c) z.2 := by
  filter_upwards [A.near,(A.conserve hB).eventually_nhds] with z hv hg
  rintro c
  rcases z with ⟨a,t⟩
  have he : (fun b ↦ kinetic B p (A.tr (b,t))) =ᶠ[𝓝 a] kinetic B p :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hg
  have du : DifferentiableAt ℝ (fun b ↦ A.tr (b,t)) a :=
    (A.regular.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have df := (kinetic_reg (a:=A.tr (a,t)) hB hv.1).differentiableAt (by simp)
  have hd := (df.hasFDerivAt.comp a du.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hh := Rays.pairing_rate hB hv.point hv.speed (hv.variation c) hv.1
  rw [add_neg_cancel,map_zero,zero_apply,zero_add] at hh
  change HasDerivAt (A.pairing a c) (fderiv ℝ (kinetic B p) a c) t
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,slice_df A.regular,kinetic_df hB hv.1,A.tr_df]
  change HasDerivAt (A.pairing a c) (gForm B p (A.pos (a,t)) (A.vel (a,t))
    (gamma B p (A.pos (a,t)) (fderiv ℝ A.pos (a,t) (c,0)) (A.vel (a,t)) +
      fderiv ℝ A.vel (a,t) (c,0))) t
  rwa [hB.gamma_symm hv.1]

theorem variation (A : Stream B p a₀) :
    ∀ᶠ z in 𝓝 (a₀,(0:ℝ)), ∀ c : Phase d, fderiv ℝ (kinetic B p) z.1 c = 0 →
      gForm B p (A.pos z) (A.vel z) (fderiv ℝ A.pos z (c,0)) =
        gForm B p z.1.1 z.1.2 c.1 := by
  filter_upwards [whole_segment (A.pairing_rate hB)] with z hz
  intro c hc
  have he := straight_constant (t:=z.2) (f:=A.pairing z.1 c)
    fun s hs ↦ hc ▸ hz s hs c
  simpa only [pairing,pos_zero,vel_zero,pos_initial] using he

end Stream

end Rays

end RobustWave
