module

public import Solution.TransverseClip

/-! A real field with exact trace, support and residual formulas, at any finite order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}


def coeffs (p : Knobs) (ξ : Vec d) (y₀ : Site d) (j : ℕ) := T.lift (T.amp j) p ξ y₀

def field (p : Knobs) (ξ : Vec d) (y₀ : Site d) (l q η : ℝ) (m : ℕ) :=
  series (T.coeffs p ξ y₀) (T.phi ξ) l q η m

theorem coeffs_reg (p : Knobs) (ξ : Vec d) (y₀ : Site d) (j : ℕ) :
    Sm (T.coeffs p ξ y₀ j) := T.lift_reg (T.amp_reg j) p ξ y₀

theorem field_reg (p : Knobs) (ξ : Vec d) (y₀ : Site d) (l q η : ℝ) (m : ℕ) :
    Sm (T.field p ξ y₀ l q η m) :=
  series_reg (T.coeffs_reg p ξ y₀) (T.phi_reg ξ) l q η m

theorem coeffs_support (h : 1 < ‖(T.place p ξ y₀ z).2.2‖) (j : ℕ) :
    T.coeffs p ξ y₀ j z = 0 := T.amp_narrow j _ h

theorem field_support (h : 1 < ‖(T.place p ξ y₀ z).2.2‖) (l q η : ℝ) (m : ℕ) :
    T.field p ξ y₀ l q η m z = 0 := by
  rw [field,series_tr (fun _ ↦ T.coeffs_support h _),T.coeffs_support h,zero_mul]

theorem coeffs_trace (h : T.span (ξ,z) = 0) (p : Knobs) (y₀ : Site d) (j : ℕ) :
    T.coeffs p ξ y₀ (j+1) z = 0 := by
  rw [coeffs,lift,T.amp_succ,T.solve_trace _ _ (show T.span (T.place p ξ y₀ z).2.1 = 0 from h)]
  rfl

theorem field_trace (h : T.span (ξ,z) = 0) (p : Knobs) (y₀ : Site d) (l q η : ℝ) (m : ℕ) :
    T.field p ξ y₀ l q η m z = cut (p.1⁻¹ • (T.back (ξ,z) - y₀)) * cos (l*T.phi ξ z+q) := by
  rw [field,series_tr (T.coeffs_trace h p y₀),coeffs,lift,T.amp_zero,
    T.solve_trace _ _ (show T.span (T.place p ξ y₀ z).2.1 = 0 from h)]
  simp [place,tone]

variable {T} {η : ℝ}

theorem Good.initial (hg : T.Good ξ z u) (p : Knobs) (y₀ : Site d) :
    T.op.transport (T.phi ξ) (T.coeffs p ξ y₀ 0) z = 0 :=
  hg.transport (cut_reg d) (show Sm (0 : Profile d) from contDiff_const) p y₀

theorem Good.advance (hg : T.Good ξ z u) (hp : p.1 ≠ 0) (hv : T.pot (p,z) = p.1^2 * V z)
    (y₀ : Site d) (j : ℕ) :
    T.op.transport (T.phi ξ) (T.coeffs p ξ y₀ (j+1)) z =
      p.1^2 * T.op.defect V (T.coeffs p ξ y₀ j) z := by
  unfold coeffs
  rw [T.amp_succ,hg.transport (show Sm (0 : Site d → ℝ) from contDiff_const) (T.res_reg (T.amp_reg j)),
    T.res_eq hp (T.amp_reg j) _ _ hv]

theorem Good.defect (hg : T.Good ξ z u) (hp : p.1 ≠ 0) (hv : T.pot (p,z) = p.1^2 * V z)
    (hc : η*l*p.1^2 = 1) (y₀ : Site d) (q : ℝ) (m : ℕ) :
    T.op.defect V (T.field p ξ y₀ l q η m) z =
      (η^m * p.1⁻¹^2) * tone l q m (T.phi ξ) z *
      T.lift (T.res (T.amp m)) p ξ y₀ z := by
  rw [field,series_defect (T.phi_reg ξ) (T.coeffs_reg p ξ y₀) hg.eikonal
      (hg.initial ..) (hg.advance hp hv _) hc]
  unfold lift
  rw [T.res_eq hp (T.amp_reg m) _ _ hv]
  unfold coeffs
  field_simp

end Tube

end Rays.Waves

end RobustWave
