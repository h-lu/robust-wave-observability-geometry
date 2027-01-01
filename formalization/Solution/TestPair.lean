module

public import Solution.WallSign

/-! Jet conditions and their evaluations in a fixed pair of charts, retaining both connection corrections. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}


def srcCov (q : Jet d) : Cov d := q.comp (ContinuousLinearMap.inl ℝ _ _)
def dstCov (q : Jet d) : Cov d := q.comp (ContinuousLinearMap.inr ℝ _ _)

def kick (B : Body d X) (p : X) (y v : Vec d) : Site d := (0,gamma B p y v v)

def nullV (v : Vec d) : Site d := (1,v)

def joined (r : ℝ) (v w : Vec d) : Joint d :=
  (r • nullV v, nullV w)

def cor (B : Body d X) (p : X) (j : Joint d) (r : ℝ) (v w : Vec d) : Joint d :=
  (r^2 • kick B p j.1.2 v, kick B p j.2.2 w)

def PairValue (B : Body d X) (p : X) (j : Joint d) (q : Jet d) (G : TwoForm (Joint d))
    (r : ℝ) (v w : Vec d) :=
  G (joined r v w) (joined r v w) - q (cor B p j r v w)

def Links (B : Body d X) (p : X) (j : Joint d) (q : Jet d) (G : TwoForm (Joint d)) :=
  ∀ v, Light B p j.1.2 (srcCov q) v →
    ∃ w r, Flex B p j.2.2 (dstCov q) w ∧ PairValue B p j q G r v w < 0

structure Pass (B : Body d X) (p : X) (j : Joint d) (q : Jet d)
    (G : TwoForm (Joint d)) : Prop where
  x : j.1.2 ∈ (chartAt (Vec d) p).target
  y : j.2.2 ∈ (chartAt (Vec d) p).target
  live : srcCov q ≠ 0
  front : Outward B p j.1.2 (srcCov q)
  back : Outward B p j.2.2 (dstCov q)
  links : Links B p j q G

variable {A : Type*} [TopologicalSpace A] {a₀ : A} {P : A → Jet d} {J₀ : A → Joint d}
    {G₀ : A → TwoForm (Joint d)} {V₀ W₀ : A → Vec d}

theorem src_cont (hP : ContinuousAt P a₀) : ContinuousAt (fun a ↦ srcCov (P a)) a₀ :=
  hP.clm_comp continuousAt_const
theorem dst_cont (hP : ContinuousAt P a₀) : ContinuousAt (fun a ↦ dstCov (P a)) a₀ :=
  hP.clm_comp continuousAt_const

theorem pair_cont [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (hj : ContinuousAt J₀ a₀) (hP : ContinuousAt P a₀)
    (hG : ContinuousAt G₀ a₀) (hV : ContinuousAt V₀ a₀) (hW : ContinuousAt W₀ a₀)
    (hx : (J₀ a₀).1.2 ∈ (chartAt (Vec d) p).target)
    (hy : (J₀ a₀).2.2 ∈ (chartAt (Vec d) p).target) (r : ℝ) :
    ContinuousAt (fun a ↦ PairValue B p (J₀ a) (P a) (G₀ a) r (V₀ a) (W₀ a)) a₀ := by
  have h₁ : ContinuousAt (fun a ↦ joined r (V₀ a) (W₀ a)) a₀ :=
    by unfold joined nullV; fun_prop
  have h₂ : ContinuousAt (fun a ↦ cor B p (J₀ a) r (V₀ a) (W₀ a)) a₀ :=
    by
      have hA := hB.gamma_cont hj.fst.snd hx hV hV
      have hC := hB.gamma_cont hj.snd.snd hy hW hW
      unfold cor kick
      fun_prop
  exact ((hG.clm_apply h₁).clm_apply h₁).sub (hP.clm_apply h₂)

end Rays

end RobustWave
