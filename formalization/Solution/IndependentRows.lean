module

public import Solution.TriangularRows

/-! Spanning of the position and velocity rows from the three odd orders. -/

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
open Rays.Divide
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k : ℕ} {F G W : H → Vec d → ℝ} {p : H}
variable {m : ℕ} (P : Model d) (J : Straight r x) (L : Directions d m)


def separate {E : Type*} [Zero E] (v : E) (c : Bool) : E × E :=
  if c then (0,v) else (v,0)

theorem zeroth (L : Directions d m) (x : V) :
    L.long 0 x = 0 ∧ L.short 0 x = 0 := by
  have hz : Zero2 (0 : V → ℝ) x := by
    have he (v : V) : δ v 0 = 0 := by ext; simp [δ]
    exact ⟨⟨rfl,fun v ↦ by rw [he]; rfl⟩,fun u v ↦ by rw [he,he]; rfl⟩
  exact ⟨L.long_zero (show Sm (0 : V → ℝ) from contDiff_const) hz,L.short_zero hz.toZero1⟩

theorem divide_zero : J.divide 0 = 0 := by
  ext y
  simp [Straight.divide,Fiber.quotient,Fiber.mean,av,Fiber.layer,δ]

theorem op_zero : P.op 0 = 0 := by
  have he (v : V) : δ v 0 = 0 := by ext; simp [δ]
  simp [Model.op,Model.high,Model.low,he]

variable {α : Type*} (U : α → Vec d → ℝ)

structure Independent : Prop where
  low : ∀ a, ∃ i, L.long (J.divide (U i)) x = a
  mid : ∀ b, ∃ i, L.long (J.divide (U i)) x = 0 ∧ L.short (firstGain P J (U i)) x = b ∧
    secondPart P J (U i) x = (3/2) * b.1
  high : ∀ c, ∃ i, L.long (J.divide (U i)) x = 0 ∧ L.short (firstGain P J (U i)) x = 0 ∧
    nextGain P J (U i) x = c

def wallArray (i : α × Bool) :=
  let t := separate (U i.1) i.2
  deep P L (stack P J t.1 t.2) x

def faceArray (i : α × Bool) :=
  let t := separate (U i.1) i.2
  trace L (stack P J t.1 t.2) x

def freeArray (x : V) (i : α × Bool) :=
  let t := separate (U i.1) i.2
  initial t.1 t.2 x

variable {P L J U}

theorem Independent.all (h : Independent P J L U) : Covers (wallArray P J L U) := by
  let Y (i) := (L.long (J.divide (U i)) x,L.short (firstGain P J (U i)) x,nextGain P J (U i) x)
  let Z (i) := (L.short (J.divide (U i)) x,firstGain P J (U i) x)
  have hy : Covers Y := by
    apply Covers.three h.low
    · intro b
      obtain ⟨i,hi,hh,_⟩ := h.mid b
      exact ⟨i,hi,hh⟩
    intro c
    obtain ⟨i,hi,hh,hc⟩ := h.high c
    exact ⟨i,Prod.ext hi (Prod.ext hh hc)⟩
  have hz : Covers Z := by
    apply Covers.two
    · intro a
      obtain ⟨i,hi⟩ := h.low (a,0)
      exact ⟨i,congrArg Prod.fst hi⟩
    intro b
    obtain ⟨i,hi,hh,_⟩ := h.mid (b,0)
    have hu := congrArg Prod.fst hi
    have hv := congrArg Prod.fst hh
    exact ⟨i,Prod.ext hu hv⟩
  apply hy.pair hz <;> intro i <;>
    simp [wallArray,separate,deep,stack,thirdPart,secondPart,Model.two,Model.one,
      op_zero,divide_zero,(zeroth L x).1,(zeroth L x).2,Y,Z,nextGain,firstGain]

theorem Independent.face (h : Independent P J L U) : Covers (faceArray P J L U) := by
  let Y (i) := (L.long (J.divide (U i)) x,secondPart P J (U i) x)
  have hy : Covers Y := by
    apply Covers.two h.low
    intro b
    obtain ⟨i,hi,_,hc⟩ := h.mid ((2/3)*b,0)
    exact ⟨i,Prod.ext hi (hc.trans (by ring))⟩
  have hz : Covers (fun i ↦ L.short (J.divide (U i)) x) := by
    apply Covers.filled
    intro a
    obtain ⟨i,hi⟩ := h.low (a,0)
    exact ⟨i,congrArg Prod.fst hi⟩
  apply hy.pair hz <;> intro i <;>
    simp [faceArray,separate,trace,stack,secondPart,op_zero,divide_zero,
      (zeroth L x).1,(zeroth L x).2,Y]

theorem free_spans (h : ∀ a, ∃ i, (standard d).long (U i) x = a) : Covers (freeArray U x) := by
  have hy : Covers (fun i ↦ (standard d).long (U i) x) := Covers.filled h
  have hz : Covers (fun i ↦ (standard d).short (U i) x) := by
    apply Covers.filled
    intro a
    obtain ⟨i,hi⟩ := h (a,0)
    exact ⟨i,congrArg Prod.fst hi⟩
  apply hy.pair hz <;> intro i <;> simp [freeArray,separate,initial,(zeroth _ x).1,(zeroth _ x).2]

end Recovery

end RobustWave
