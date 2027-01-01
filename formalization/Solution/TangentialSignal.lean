module

public import Solution.CauchySignal

/-! Tangency of the bracket recovers ordered second derivatives from symmetric wall rows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Measurement Select Lorentz.Repair
open Waves (Slot)
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Directions d m} {P : Model d} {l h N t : ℝ}


def SpansPlane (L : Directions d m) (r : V → ℝ) (y : V) : Prop :=
  ∀ f, L.short f y = 0 → ∀ v, δ v r y = 0 → δ v f y = 0

theorem commutes_at (ht : Tangent r y L) (hc : SpansPlane L r y)
    (hf : Sm f) (hz : L.long f y = 0) (i j : Fin m) :
    L.act i (L.act j f) y = 0 := by
  have ha (a b) : L.act a (L.act b r) y = 0 := by
    have he : Same r y (L.act b r) 0 := ht.flat.mono fun _ hh hv ↦ hh hv b
    rw [he.deriv ht ((L.act_reg ht.reg b).contDiffAt.of_le (by simp)) contDiffAt_const a]
    simp [Directions.act,δ]
  let v := fderiv ℝ (L.D j) y (L.D i y) - fderiv ℝ (L.D i) y (L.D j y)
  have hh {a : V → ℝ} (h : Sm a) :
      L.act i (L.act j a) y - L.act j (L.act i a) y = δ v a y := by
    rw [L.bend h,L.bend h,δ_swap h (L.D j y)]
    rw [show δ v a y = _ from map_sub (fderiv ℝ a y) _ _]
    unfold δ
    ring
  have he := hc f (congrArg Prod.fst hz) v (by rw [←hh ht.reg,ha,ha,sub_self])
  have hs : (L.act i (L.act j f) y + L.act j (L.act i f) y)/2 = 0 :=
    congrFun (congrArg Prod.snd hz) s(i,j)
  linarith only [he,hs,hh hf]

def faceSensor (ht : Tangent r y L) (hc : SpansPlane L r y) : Sensor L y (Trace m) where
  input := bySub (fun s ↦ ((L.long s.f y,s.b),L.short s.g y))
    (fun a b ↦ Prod.ext (Prod.ext (L.long_sub a.hf b.hf y) rfl) (L.short_sub a.hg b.hg y))
    (fun c a ↦ Prod.ext (Prod.ext (L.long_scale a.hf c y) rfl) (L.short_scale a.hg c y))
  top := bySub (fun s ↦ -s.b) (fun a b ↦ by rw [Signal.sub_b];ring)
    (fun c a ↦ by rw [Signal.scale_b,smul_neg])
  kill := by
    intro s hs
    change ((L.long s.f y,s.b),L.short s.g y) = 0 at hs
    have hl : L.long s.f y = 0 := congrArg (fun z ↦ z.1.1) hs
    exact ⟨congrArg Prod.fst hl,congrArg Prod.snd hs,commutes_at ht hc s.hf hl,
      neg_eq_zero.mpr (congrArg (fun z ↦ z.1.2) hs)⟩

end Recovery

end RobustWave
