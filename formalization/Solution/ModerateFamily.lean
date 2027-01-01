module

public import Solution.MomentRule

/-! Control along all convergent tracks is stable under fixed smooth pullbacks and transverse integration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Divide

open Layer Lorentz.Repair
open Packet (Thin grade_mono)
variable {d n m : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {Z : Track d (Vec d) W}
    {f g : Family ι (Vec d)} {J : Fiber (Site d)} {u v z : Site d}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞


structure Moderate (W : Weight R) (f : Family ι (Vec d)) : Prop where
  reg : ∀ i, Sm (f i)
  jets : ∀ Z : Track d (Vec d) W, Jets Z 0 false f

namespace Moderate
theorem diff (hf : Moderate W f) (v : Site d) :
    Moderate W (fun i ↦ δ v (f i)) :=
  ⟨fun i ↦ δ_reg (hf.reg i) v,fun Z ↦ (hf.jets Z).next v⟩

theorem sub (hf : Moderate W f) (hg : Moderate W g) : Moderate W (f-g) :=
  ⟨fun i ↦ (hf.reg i).sub (hg.reg i),fun Z ↦ (hf.jets Z).sub (hg.jets Z)⟩

theorem pull (hf : Moderate W f) {φ : Site n → Site d} (hφ : Sm φ) :
    Moderate W (fun i ↦ f i ∘ φ) :=
  ⟨fun i ↦ (hf.reg i).comp hφ,fun _ ↦ Jets.compose (smooth_map hφ) (hf.jets _)⟩

theorem beam {A : ι → Waves.Beam d} (h : Waves.Range R A) (T : Waves.Tube d) :
    Moderate W (fun i ↦ (A i).wave T) := ⟨fun _ ↦ Waves.Beam.wave_reg ..,h.field T⟩

variable (hf : Moderate W f) (hr : Thin R)
include hf hr

theorem mean_value (J : Fiber (Site d)) (Z : Track d (Vec d) W) (n : ℕ) :
    Grade W 0 false (fun i ↦ J.mean n (f i) (Z.atPt i)) := by
  choose s hs hs' using fun i ↦ av_bound (J.layer_reg (hf.reg i) n) (Z.atPt i)
  obtain ⟨t,_,ht⟩ := hr.compact isCompact_Icc (Eventually.of_forall hs)
  let Y : Track d (Vec d) W :=
    ⟨fun i ↦ J.point (Z.atPt i,s i), J.point (Z.limit,t),
      J.point_reg.continuous.continuousAt.tendsto.comp (Z.tend.prodMk_nhds ht)⟩
  have hp : Poly R (fun i ↦ (s i-1)^n) :=
    Poly.lim ((ht.sub tendsto_const_nhds).pow n)
  have ha := (Grade.plain hp W).mul (hf.jets Y).value
  exact grade_mono ha (Eventually.of_forall hs')

theorem mean (J : Fiber (Site d)) (n : ℕ) :
    Moderate W (fun i ↦ J.mean n (f i)) := by
  refine ⟨fun i ↦ J.mean_reg (hf.reg i) _,fun Z m ↦ ?_⟩
  induction m generalizing f n with
  | zero =>
    exact ⟨Eventually.of_forall (fun i ↦ StarFront.Kernel.local_flat (J.mean_reg (hf.reg i) n) _),
      hf.mean_value hr J Z n⟩
  | succ m ih =>
    refine Bound.grow (Eventually.of_forall fun i ↦
      StarFront.Kernel.local_flat (J.mean_reg (hf.reg i) n) _) (hf.mean_value hr J Z n) ?_
    intro v
    apply ((ih (hf.diff v) n).add ((ih (hf.diff J.vec) (n+1)).smul (J.linear v))).congr
    exact Eventually.of_forall fun i ↦ Filter.EventuallyEq.of_eq (J.df_mean (hf.reg i) n v).symm

theorem quotient (J : Fiber (Site d)) :
    Moderate W (fun i ↦ J.quotient (f i)) := (hf.diff J.vec).mean hr J 0

end Moderate

end Rays.Divide

end RobustWave
