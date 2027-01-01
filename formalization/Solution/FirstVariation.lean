module

public import Solution.Kinetic

/-! Metric conservation and the two endpoint terms in the first variation of geodesic energy. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


theorem tr_df (A : Flight B p x) (z b : View d) :
    fderiv ℝ A.tr z b = (fderiv ℝ A.pos z b, fderiv ℝ A.vel z b) := by
  have h := (A.regular.differentiable (by simp) z).hasFDerivAt
  unfold pos vel
  rw [h.fst.fderiv,h.snd.fderiv]
  rfl

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Good.conserve (h : A.Good a) (ht : t ∈ Icc (0:ℝ) 1) :
    kinetic B p (A.tr (a,t)) = kinetic B p a := by
  have hd (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun r ↦ kinetic B p (A.tr (a,r))) 0 s := by
    have he := h s ⟨hs.1,hs.2.trans ht.2⟩
    have hh := ((kinetic_reg (a:=A.tr (a,s)) hB he.1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s he.rate
    rwa [no_loss hB he.1] at hh
  simpa using constant_rate ht.1 hd

theorem Good.conserve_df (h : A.Good a) (ht : t ∈ Icc (0:ℝ) 1) (c : Phase d) :
    fderiv ℝ (kinetic B p) (A.tr (a,t)) (fderiv ℝ A.tr (a,t) (c,0)) =
      fderiv ℝ (kinetic B p) a c := by
  have he : (fun b ↦ kinetic B p (A.tr (b,t))) =ᶠ[𝓝 a] kinetic B p :=
    h.near.mono fun b hb ↦ hb.conserve hB ht
  have du : DifferentiableAt ℝ (fun b ↦ A.tr (b,t)) a :=
    (A.regular.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have df := (kinetic_reg (a:=A.tr (a,t)) hB (h t ht).1).differentiableAt (by simp)
  have hd := (df.hasFDerivAt.comp a du.hasFDerivAt).congr_of_eventuallyEq he.symm
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,slice_df A.regular]

def pairing (A : Flight B p x) (a c : Phase d) (s : ℝ) :=
  gForm B p (A.pos (a,s)) (A.vel (a,s)) (fderiv ℝ A.pos (a,s) (c,0))

theorem Good.pairing_rate (h : A.Good a) (ht : t ∈ Icc (0:ℝ) 1) (c : Phase d) :
    HasDerivAt (A.pairing a c) (fderiv ℝ (kinetic B p) a c) t := by
  have hv := h t ht
  have he := Rays.pairing_rate hB hv.point hv.speed (hv.variation c) hv.1
  rw [add_neg_cancel,map_zero,zero_apply,zero_add] at he
  rw [←h.conserve_df hB ht, kinetic_df hB hv.1,A.tr_df]
  change HasDerivAt (A.pairing a c) (gForm B p (A.pos (a,t)) (A.vel (a,t))
    (gamma B p (A.pos (a,t)) (fderiv ℝ A.pos (a,t) (c,0)) (A.vel (a,t)) +
      fderiv ℝ A.vel (a,t) (c,0))) t
  rwa [hB.gamma_symm hv.1]

theorem Good.variation (h : A.Good a) (c : Phase d) :
    fderiv ℝ (kinetic B p) a c =
      gForm B p (A.pos (a,1)) (A.vel (a,1)) (fderiv ℝ A.pos (a,1) (c,0)) -
      gForm B p a.1 a.2 c.1 := by
  have he := constant_rate (zero_le_one : (0:ℝ) ≤ 1) (fun _ ht ↦ h.pairing_rate hB ht c)
  simp only [pairing,pos_zero,vel_zero,pos_initial,one_smul] at he
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm,←he])

end Flight

end Rays

end RobustWave
