module

public import Solution.RecoverCauchy

/-! Banach-parameterized readings of the two compatible Cauchy components. -/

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


def secondPart (f : V → ℝ) := J.divide (P.op f)
def thirdPart (f : V → ℝ) := J.divide (P.op (P.op f))

def stack (f g : V → ℝ) : Stack d :=
  ((J.divide f,secondPart P J f,thirdPart P J f),J.divide g,secondPart P J g)

def firstGain (f : V → ℝ) := P.one (J.divide f) (secondPart P J f)
def nextGain (f : V → ℝ) := P.two (J.divide f) (secondPart P J f) (thirdPart P J f)

def reader (F : H → V → ℝ) (z : (H × H) × V) :=
  deep P L (stack P J (F z.1.1) (F z.1.2)) z.2

def faceReader (F : H → V → ℝ) (z : (H × H) × V) :=
  trace L (stack P J (F z.1.1) (F z.1.2)) z.2

def flatReader (F : H → V → ℝ) (z : (H × H) × V) :=
  initial (F z.1.1) (F z.1.2) z.2

namespace Vary
variable (h : Vary 9 F)
include h

theorem first : Vary 8 (fun p ↦ J.divide (F p)) := h.divide J
theorem second : Vary 6 (fun p ↦ secondPart P J (F p)) := (h.act P).divide J
theorem third : Vary 4 (fun p ↦ thirdPart P J (F p)) := ((h.act P).act P).divide J
theorem gain : Vary 6 (fun p ↦ firstGain P J (F p)) :=
  (h.second P J).sub ((h.first J).act P)
theorem next : Vary 4 (fun p ↦ nextGain P J (F p)) :=
  ((h.third P J).sub ((h.second P J).act P)).sub ((h.gain P J).act P)

theorem long : Continuous (fun z : H × V ↦ L.long (J.divide (F z.1)) z.2) :=
  L.long_cont ((h.first J).lower (by decide))

theorem short : Continuous (fun z : H × V ↦ L.short (J.divide (F z.1)) z.2) :=
  L.short_cont ((h.first J).lower (by decide))

theorem reader_cont : Continuous (reader P J L F) := by
  have h₁ : Continuous (fun z : (H × H) × V ↦ (z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h₂ : Continuous (fun z : (H × H) × V ↦ (z.1.2,z.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have ha := h.gain P J
  exact (((h.long J L).comp h₁).prodMk (((L.short_cont (ha.lower
    (by decide))).comp h₁).prodMk ((h.next P J).cont.comp h₁))).prodMk
      (((h.short J L).comp h₂).prodMk (ha.cont.comp h₂))

theorem faceReader_cont : Continuous (faceReader P J L F) := by
  have h₁ : Continuous (fun z : (H × H) × V ↦ (z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h₂ : Continuous (fun z : (H × H) × V ↦ (z.1.2,z.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  exact (((h.long J L).comp h₁).prodMk ((h.second P J).cont.comp h₁)).prodMk
    ((h.short J L).comp h₂)

theorem flatReader_cont : Continuous (flatReader F) :=
  (((standard d).long_cont (h.lower (by decide))).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
    (((standard d).short_cont (h.lower (by decide))).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

end Vary

end Recovery

end RobustWave
