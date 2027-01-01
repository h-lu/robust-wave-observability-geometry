module

public import Solution.SpatialLaunch
public import Solution.MeasuredJet

/-! Linear measurement of free spatial data and the missing acceleration. -/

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
variable {x y z u v : Vec d}
open Rays Measurement Select Lorentz.Repair
open Waves (Slot)
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Directions d m} {P : Model d} {l h N t : ℝ}


def shapes (d : ℕ) : Submodule ℝ (Vec d → ℝ) where
  carrier := {f | Sm f}
  add_mem' := fun ha hb ↦ plus ha hb
  zero_mem' := show Sm (0 : Vec d → ℝ) from contDiff_const
  smul_mem' := fun c _ hf ↦ scale hf c

abbrev Signal (d : ℕ) := shapes d × shapes d × ℝ

namespace Signal
variable (s : Signal d)
def f : V → ℝ := s.1
def g : V → ℝ := s.2.1
def b : ℝ := s.2.2
theorem hf : Sm s.f := s.1.property
theorem hg : Sm s.g := s.2.1.property

def of {F G : V → ℝ} (hf : Sm F) (hg : Sm G) (b : ℝ) : Signal d := (⟨F,hf⟩,⟨G,hg⟩,b)
theorem sub_f (s z : Signal d) : (s-z).f = s.f-z.f := rfl
theorem sub_g (s z : Signal d) : (s-z).g = s.g-z.g := rfl
theorem sub_b (s z : Signal d) : (s-z).b = s.b-z.b := rfl
theorem scale_f (s : Signal d) (a : ℝ) : (a • s).f = a • s.f := rfl
theorem scale_g (s : Signal d) (a : ℝ) : (a • s).g = a • s.g := rfl
theorem scale_b (s : Signal d) (a : ℝ) : (a • s).b = a • s.b := rfl
end Signal

structure Sensor (L : Directions d m) (y : V) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  input : Signal d →ₗ[ℝ] E
  top : Signal d →ₗ[ℝ] ℝ
  kill : ∀ s, input s = 0 →
    L.short s.f y = 0 ∧ L.short s.g y = 0 ∧
      (∀ i j, L.act i (L.act j s.f) y = 0) ∧ top s = 0

def standardSensor (L : Directions d m) (y : V) (P : Model d) : Sensor L y (Initial d) where
  input := bySub (fun s ↦ initial s.f s.g y)
    (fun a b ↦ Prod.ext ((standard d).long_sub a.hf b.hf y)
      ((standard d).short_sub a.hg b.hg y))
    (fun c a ↦ Prod.ext ((standard d).long_scale a.hf c y)
      ((standard d).short_scale a.hg c y))
  top := bySub (fun s ↦ -P.op s.f y)
    (fun a b ↦ by rw [Signal.sub_f,P.op_sub a.hf b.hf,Pi.sub_apply]; ring)
    (fun c a ↦ by rw [Signal.scale_f,P.op_smul a.hf,Pi.smul_apply,smul_neg])
  kill := by
    intro s hs
    change initial s.f s.g y = 0 at hs
    have hf := Directions.std2 s.hf (congrArg Prod.fst hs)
    have hg := Directions.std1 (congrArg Prod.snd hs)
    refine ⟨L.short_zero hf.toZero1,L.short_zero hg,fun i j ↦ ?_,?_⟩
    · rw [L.bend s.hf,hf.second,hf.first,add_zero]
    exact neg_eq_zero.mpr (P.op_zero hf)

end Recovery

end RobustWave
