module

public import Solution.SymbolBounds
public import Solution.EdgeJets

/-! Frequency, inverse width, trace center and launch parameters for an individual real wave. -/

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


structure Beam (d : ℕ) where
  K : ℝ
  mass : ℝ
  freq : ℝ
  shift : ℝ
  ξ : Vec d
  center : Site d

namespace Beam
variable (D : Beam d)
def knobs : Knobs := (D.K⁻¹,D.mass / D.K)
def ratio := D.K^2 / D.freq
def stamp (T : Tube d) := T.roll D.knobs D.ξ D.center D.freq D.shift D.ratio
def wave (T : Tube d) :=
  T.field D.knobs D.ξ D.center D.freq D.shift D.ratio (T.order D.K)
def err (T : Tube d) := T.rem (T.order D.K) ∘ D.stamp T
def source (T : Tube d) := (D.ratio ^ T.order D.K * D.K^2) • D.err T

theorem wave_reg (T : Tube d) : Sm (D.wave T) := T.field_reg ..
theorem err_reg (T : Tube d) : Sm (D.err T) := (T.rem_reg _).comp (T.roll_reg ..)
theorem source_reg (T : Tube d) : Sm (D.source T) := contDiff_const.smul (D.err_reg T)

structure Valid : Prop where
  high : 1 ≤ D.K
  mass : |D.mass| ≤ D.K
  freq : D.K ^ 3 ≤ D.freq

variable {D} {T : Tube d}

namespace Valid
theorem pos (h : D.Valid) : 0 < D.K := zero_lt_one.trans_le h.high
theorem carrier (h : D.Valid) : 0 < D.freq := (pow_pos h.pos _).trans_le h.freq
theorem param (h : D.Valid) : D.knobs.1 ≠ 0 := inv_ne_zero h.pos.ne'
theorem cancel (h : D.Valid) : D.ratio * D.freq * D.knobs.1^2 = 1 := by
  rw [ratio,div_mul_cancel₀ _ h.carrier.ne',knobs,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ h.pos.ne')]

theorem small (h : D.Valid) : |D.ratio| ≤ D.K⁻¹ := by
  rw [ratio,abs_of_pos (div_pos (pow_pos h.pos _) h.carrier),div_le_iff₀ h.carrier,
    ←div_eq_inv_mul,le_div_iff₀ h.pos,←pow_succ]
  exact h.freq

theorem light (h : D.Valid) : ‖D.knobs‖ ≤ 1 := by
  simp only [knobs,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_inv,abs_div,abs_of_pos h.pos]
  exact ⟨inv_le_one_of_one_le₀ h.high,(div_le_one h.pos).mpr h.mass⟩

theorem defect (h : D.Valid) (hg : T.Good D.ξ z u)
    (hv : T.pot (D.knobs,z) = D.knobs.1^2 * V z) :
    T.op.defect V (D.wave T) z = D.source T z := by
  rw [wave,hg.rem_roll h.param hv h.cancel,source,Pi.smul_apply,smul_eq_mul]
  simp only [knobs,inv_inv]
  rfl

end Valid
end Beam

end Rays.Waves

end RobustWave
