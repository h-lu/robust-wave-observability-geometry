module

public import Solution.DirectionalRows

/-! The space of local compatible quotient triples with the first two iterates for position and the first iterate for velocity. -/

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
variable {m : ℕ} (P : Model d) (L : Directions d m)


abbrev Stack (n : ℕ) :=
  ((Vec n → ℝ) × (Vec n → ℝ) × (Vec n → ℝ)) × ((Vec n → ℝ) × (Vec n → ℝ))

structure Link (r : V → ℝ) (x : V) (a b : V → ℝ) : Prop where
  reg : Sm a
  next : Sm b
  rule : r*b =ᶠ[𝓝 x] P.op (r*a)

structure Proper (r : V → ℝ) (x : V) (s : Stack d) : Prop where
  position : Link P r x s.1.1 s.1.2.1
  again : Link P r x s.1.2.1 s.1.2.2
  velocity : Link P r x s.2.1 s.2.2

def deep (s : Stack d) (x : V) : Deep m :=
  ((L.long s.1.1 x,L.short (P.one s.1.1 s.1.2.1) x,P.two s.1.1 s.1.2.1 s.1.2.2 x),
   (L.short s.2.1 x,P.one s.2.1 s.2.2 x))

def trace (s : Stack d) (x : V) : Trace m :=
  ((L.long s.1.1 x,s.1.2.1 x),L.short s.2.1 x)

def raw (r : V → ℝ) (s : Stack d) (x : V) : Initial d :=
  ((standard d).long (r*s.1.1) x,(standard d).short (r*s.2.1) x)

variable {P} {s t : Stack d} {a' b' : Vec d → ℝ}

theorem Link.sub (h : Link P r x a b) (h' : Link P r x a' b') (hr : Sm r) :
    Link P r x (a-a') (b-b') := by
  refine ⟨less h.reg h'.reg,less h.next h'.next,?_⟩
  rw [mul_sub,mul_sub,Model.op_sub P (times hr h.reg) (times hr h'.reg)]
  exact Filter.EventuallyEq.sub h.rule h'.rule

theorem Link.smul (h : Link P r x a b) (hr : Sm r) (c : ℝ) :
    Link P r x (c • a) (c • b) := by
  refine ⟨scale h.reg c,scale h.next c,?_⟩
  rw [mul_smul_comm,mul_smul_comm,P.op_smul (times hr h.reg)]
  filter_upwards [h.rule] with y hy
  exact congrArg (c • ·) hy

theorem Proper.sub (h : Proper P r x s) (h' : Proper P r x t) (hr : Sm r) :
    Proper P r x (s-t) :=
  ⟨h.position.sub h'.position hr,h.again.sub h'.again hr,h.velocity.sub h'.velocity hr⟩

theorem Proper.smul (h : Proper P r x s) (hr : Sm r) (c : ℝ) : Proper P r x (c • s) :=
  ⟨h.position.smul hr c,h.again.smul hr c,h.velocity.smul hr c⟩

theorem Proper.kernel (h : Proper P r x s) (hr : Sm r) (hn : r x ≠ 0)
    (hz : raw r s x = 0) : deep P L s x = 0 := by
  have h₂ := Directions.std2 (times hr h.position.reg) (congrArg Prod.fst hz)
  have h₁ := Directions.std1 (congrArg Prod.snd hz)
  have hp := h₂.remove h.position.reg hr hn
  have hv := h₁.remove h.velocity.reg hr hn
  exact Prod.ext (Prod.ext (L.long_zero h.position.reg hp) (Prod.ext
    (L.short_zero (P.one_zero hr h.position.reg h.again.reg hn h.position.rule h₂))
    (P.two_val hr h.position.reg h.again.reg hn h.position.rule h.again.rule h₂)))
    (Prod.ext (L.short_zero hv) (P.one_val hr h.velocity.reg hn h.velocity.rule h₁))

def strata (P : Model d) (hr : Sm r) (x : V) : Submodule ℝ (Stack d) where
  carrier := {s | Proper P r x s}
  zero_mem' := by
      have h : Link P r x 0 0 := by
        refine ⟨contDiff_const,contDiff_const,?_⟩
        rw [mul_zero]
        apply EventuallyEq.of_eq
        have he (v : V) : δ v 0 = 0 := by ext; simp [δ]
        simp [Model.op,Model.high,Model.low,he]
      exact ⟨h,h,h⟩
  smul_mem' c _ h := Proper.smul h hr c
  add_mem' {s t} h h' := by
    change Proper P r x (s+t)
    rw [← sub_neg_eq_add,← neg_one_smul ℝ t]
    exact Proper.sub h (Proper.smul h' hr _) hr

end Recovery

end RobustWave
