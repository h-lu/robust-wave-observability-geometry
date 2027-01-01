module

public import Solution.ShiftPacking

/-! §6. Normalized data and the quantitative motion of first jets and of the contracted second jet near the null cone. The coefficient space can be infinite. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}

abbrev Flat (d : ℕ) := ℝ × Vec d
abbrev Row (d : ℕ) := ℝ × Flat d
abbrev Extra (d : ℕ) := (ℝ × ℝ) × Flat d

def form (x y : Flat d) : ℝ := ⟪x.2,y.2⟫ - x.1*y.1

theorem form_self (x : Flat d) : form x x = ‖x.2‖^2 - x.1^2 := by
  simp [form,pow_two]

structure Reading (d : ℕ) where
  row : Row d
  q : Flat d

namespace Reading
variable (w : Reading d)

abbrev v := w.row.1
abbrev p := w.row.2
abbrev Q := form w.p w.p
abbrev S := form w.p w.q
abbrev Z := form w.q w.q

def size := w.v^2 + w.Q^2 + w.S^2 + w.Z^2

def residual (c : ℝ) := w.q - c • w.p

theorem residual_sq (c : ℝ) : form (w.residual c) (w.residual c) =
    w.Z - 2*c*w.S + c^2*w.Q := by
  simp only [residual, Q,S,Z, form, Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,
    Prod.smul_fst,smul_eq_mul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm w.q.2 w.p.2]
  ring

def NearNull : Prop := 2 * |w.Q| ≤ w.p.1^2

def Test (τ c K : ℝ) : Prop :=
  |w.v| ≤ τ ∧ |w.Q| ≤ τ ∧ ‖w.residual c‖ ≤ τ ∧ 1/K ≤ |w.p.1|

end Reading

variable {J : Type*} {R : (J → ℝ) → Reading d}

structure Drive (K : ℝ) (R : (J → ℝ) → Reading d) where
  rowCont : Continuous (fun x ↦ (R x).row)
  qCont : Continuous (fun x ↦ (R x).q)
  push : Row d → Flat d → J → ℝ
  cost : ∀ x y j, |push x y j| ≤ K * max ‖x‖ ‖y‖
  add : ∀ x y x' y', push x y - push x' y' = push (x-x') (y-y')
  first : ∀ u ∈ cube J, ∀ v ∈ cube J, ∀ x y, u - v = push x y → (R u).row - (R v).row = x
  expand : ∀ u ∈ cube J, ∀ v ∈ cube J, ∀ x y, u - v = push x y → (R u).NearNull →
    ‖y‖ * |(R u).p.1| ≤ K * (‖(R u).q - (R v).q‖ + ‖x‖)

def Control (K : ℝ) (F : (I → ℝ) → Reading d) : Prop :=
  ∃ s : Finset I, (s.card:ℝ) ≤ K ∧ ∃ R : (s → ℝ) → Reading d,
    (∀ u, F u = R (s.restrict u)) ∧ Nonempty (Drive K R)

def Good (K : ℝ) (F : (I → ℝ) → Reading d) : Prop :=
  10 ≤ K ∧ Control K F

theorem Drive.relax (D : Drive K R) (h : K ≤ L) : Nonempty (Drive L R) :=
  ⟨{ D with cost := fun x y j ↦ (D.cost x y j).trans (by gcongr)
            expand := fun u hu v hv x y he hn ↦ (D.expand u hu v hv x y he hn).trans
              (by gcongr) }⟩

theorem Good.relax {F : (I → ℝ) → Reading d} (hg : Good K F) (h : K ≤ L) : Good L F := by
  obtain ⟨ha,t,ht,R,he,⟨D⟩⟩ := hg
  exact ⟨ha.trans h,t,ht.trans h,R,he,D.relax h⟩

end Select

end RobustWave
