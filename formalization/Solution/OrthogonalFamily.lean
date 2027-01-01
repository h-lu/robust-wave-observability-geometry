module

public import Solution.OrthogonalField

/-! Smooth local orthonormal frames adapted to any launch slice. -/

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

namespace Ortho
variable {n : ℕ} {ρ : Vec d → ℝ} {G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
  {U : Fin n → Vec d} {V : Fin n → Vec d → Vec d}


def prepend (u : Vec d) (U : Fin n → Vec d) : Fin (n+1) → Vec d := Fin.cons u U

theorem head (u : Vec d) (U : Fin n → Vec d) : prepend u U 0 = u := by simp [prepend]
theorem tail (u : Vec d) (U : Fin n → Vec d) (i : Fin n) :
    prepend u U i.succ = U i := by simp [prepend]

theorem cons (h : Unit (gForm B p x) U)
    (ha : gForm B p x u u = 1) (ho : ∀ i, gForm B p x (U i) u = 0) :
    Unit (gForm B p x) (prepend u U) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [head,tail,ha,ho,h _ _,gForm_symm B p x u,Ne.symm (Fin.succ_ne_zero _)]

def Pre (N : Vec d → Vec d) (V : Fin n → Vec d → Vec d) : Fin (n+1) → Vec d → Vec d :=
  Fin.cons N V

theorem eval_pre (N : Vec d → Vec d) (V : Fin n → Vec d → Vec d) (x : Vec d) :
    eval (Pre N V) x = prepend (N x) (eval V x) := by
  ext i
  cases i using Fin.cases <;> simp [eval,Pre,prepend]

theorem smooth_pre {N : Vec d → Vec d} (h : Sm N) (h' : ∀ i, Sm (V i)) :
    ∀ j, Sm (Pre N V j) := by
  intro j
  cases j using Fin.cases <;> simp [Pre,h,h']

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem normals {N : Vec d → Vec d} (hN : Sm N)
    (hu : ∀ᶠ y in 𝓝 x, gForm B p y (N y) (N y) = 1)
    (hx : x ∈ (chartAt (Vec d) p).target) (hn : n < d) :
    ∃ V : Fin n → Vec d → Vec d, (∀ i, Sm (V i)) ∧ ∀ᶠ y in 𝓝 x,
      Unit (gForm B p y) (eval V y) ∧ ∀ i, gForm B p y (V i y) (N y) = 0 := by
  induction n with
  | zero =>
    exact ⟨0,fun i ↦ i.elim0,Eventually.of_forall fun _ ↦ ⟨fun i ↦ i.elim0,fun i ↦ i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨V,hV,he⟩ := ih (by omega)
    have hv : ∀ᶠ y in 𝓝 x, Unit (gForm B p y) (eval (Pre N V) y) := by
      filter_upwards [he,hu] with y hy hy'
      rw [eval_pre]
      exact cons hy.1 hy' hy.2
    obtain ⟨F,hF,h⟩ := extend hB hn hx (smooth_pre hN hV) hv
    refine ⟨Pre F V,smooth_pre hF hV,?_⟩
    filter_upwards [h,he] with y hf hv'
    rw [eval_pre]
    refine ⟨cons hv'.1 hf.1 fun i ↦ by simpa [Pre,eval] using hf.2 i.succ,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa [Pre,gForm_symm B p y (F y)] using hf.2 0
    | succ i => simpa [Pre] using hv'.2 i

theorem adapted (h : Optics.Launch B p x v ρ) (hn : d=n+1) :
    ∃ V : Fin (n+1) → Vec d → Vec d, (∀ i, Sm (V i)) ∧ ∀ᶠ y in 𝓝 x,
      Unit (gForm B p y) (eval V y) ∧ V 0 y = unitOut B p ρ y := by
  have ht := ((chartAt _ _).open_target.eventually_mem h.center).and
    ((h.smooth.continuous_fderiv (by simp)).continuousAt.eventually_ne h.normal)
  obtain ⟨N,hN,he⟩ := Waves.extend_germ (f:=unitOut B p ρ)
    (ht.mono fun y hy ↦ hB.unit_reg hy.1 h.smooth.contDiffAt hy.2)
  have hu : ∀ᶠ y in 𝓝 x, gForm B p y (N y) (N y) = 1 := by
    filter_upwards [ht,he] with y hy hn'
    rw [hn']; exact Optics.normal_one B hy.1 hy.2
  obtain ⟨V,hV,hv⟩ := normals (n:=n) hB hN hu h.center (by omega)
  refine ⟨Pre N V,smooth_pre hN hV,?_⟩
  filter_upwards [he,hu,hv] with y h₁ h₂ h₃
  rw [eval_pre]
  exact ⟨cons h₃.1 h₂ h₃.2,by simpa [Pre] using h₁⟩

end Ortho

end Rays

end RobustWave
