module

public import Solution.OppositeEnd

/-! Exact derivative decompositions for the corrected trigonometric polynomials before exponential multiplication. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞
namespace Family
variable (P : Family E) {z : Point E}

def a₁ := atom P.A 1 0
def a₂ := atom P.B 0 1

theorem sa₁ : Sm P.a₁ := (lift_reg P.ends.left).mul (mode_reg _ _)
theorem sa₂ : Sm P.a₂ := (lift_reg P.ends.right).mul (mode_reg _ _)

theorem hp : P.h = P.a₁ + P.a₂ + lift P.ε * P.H.u := rfl

theorem a₁i (z : Point E) : δ angX P.a₁ z = -P.A z.1 * Real.sin z.2.1 := by
  rw [a₁,atom,δ_lift_mul (w := angX) P.ends.left (mode_reg _ _) rfl,δ_mode]
  simp [arg,sine,lift,angX]

theorem a₂j (z : Point E) : δ angY P.a₂ z = -P.B z.1 * Real.sin z.2.2 := by
  rw [a₂,atom,δ_lift_mul (w := angY) P.ends.right (mode_reg _ _) rfl,δ_mode]
  simp [arg,sine,lift,angY]

theorem a₁j : δ angY P.a₁ = 0 := by
  rw [a₁,atom,δ_lift_mul (w := angY) P.ends.left (mode_reg _ _) rfl,δ_mode]
  ext z
  simp [arg,lift,angY]

theorem a₂i : δ angX P.a₂ = 0 := by
  rw [a₂,atom,δ_lift_mul (w := angX) P.ends.right (mode_reg _ _) rfl,δ_mode]
  ext z
  simp [arg,lift,angX]

theorem dx : δ angX P.h = δ angX P.a₁ + lift P.ε * δ angX P.H.u := by
  have e : Sm (lift P.ε * P.H.u) := (lift_reg P.se).mul P.H.wave.reg
  have d : Sm (P.a₁ + P.a₂) := P.ends.reg
  rw [P.hp,δ_add d e,δ_add P.sa₁ P.sa₂,P.a₂i,add_zero,
    δ_lift_mul (w := angX) P.se P.H.wave.reg rfl]

theorem dy : δ angY P.h = δ angY P.a₂ + lift P.ε * δ angY P.H.u := by
  have e : Sm (lift P.ε * P.H.u) := (lift_reg P.se).mul P.H.wave.reg
  have d : Sm (P.a₁ + P.a₂) := P.ends.reg
  rw [P.hp,δ_add d e,δ_add P.sa₁ P.sa₂,P.a₁j,zero_add,
    δ_lift_mul (w := angY) P.se P.H.wave.reg rfl]

theorem pair {w r : Point E} (hw : w.1 = 0) (hr : r.1 = 0) :
    δ w (δ r P.h) = atom (fun x ↦ P.A x * -(arg 1 0 r*arg 1 0 w)) 1 0 +
      atom (fun x ↦ P.B x * -(arg 0 1 r*arg 0 1 w)) 0 1 +
      lift P.ε * δ w (δ r P.H.u) := by
  have e : Sm (lift P.ε * P.H.u) := (lift_reg P.se).mul P.H.wave.reg
  have d : Sm (P.a₁ + P.a₂) := P.ends.reg
  change δ₂ w r P.h = _
  rw [P.hp,δ₂_add d e,δ₂_add P.sa₁ P.sa₂,δ₂_lift_mul P.se P.H.wave.reg hw hr,
    a₁,a₂,δ₂_atom P.ends.left _ _ hw hr,δ₂_atom P.ends.right _ _ hw hr]
  rfl

theorem dxx :
    δ angX (δ angX P.h) = -P.a₁ + lift P.ε * δ angX (δ angX P.H.u) := by
  rw [P.pair (w := angX) (r := angX) rfl rfl]
  ext z
  simp [a₁,arg,atom,lift,angX]

theorem dxy :
    δ angX (δ angY P.h) = lift P.ε * δ angX (δ angY P.H.u) := by
  rw [P.pair (w := angX) (r := angY) rfl rfl]
  ext z
  simp [arg,atom,lift,angX,angY]

theorem dyx :
    δ angY (δ angX P.h) = lift P.ε * δ angY (δ angX P.H.u) := by
  rw [P.pair (w := angY) (r := angX) rfl rfl]
  ext z
  simp [arg,atom,lift,angX,angY]

theorem dyy :
    δ angY (δ angY P.h) = -P.a₂ + lift P.ε * δ angY (δ angY P.H.u) := by
  rw [P.pair (w := angY) (r := angY) rfl rfl]
  ext z
  simp [a₂,arg,atom,lift,angY]

theorem dt (z : Point E) : δ (slow P.dir) P.h z = δ P.dir P.A z.1 * Real.cos z.2.1 +
    δ P.dir P.B z.1 * Real.cos z.2.2 + P.ε z.1 * δ (slow P.dir) P.H.u z := by
  have e : Sm (lift P.ε * P.H.u) := (lift_reg P.se).mul P.H.wave.reg
  have d : Sm (P.a₁ + P.a₂) := P.ends.reg
  rw [P.hp,δ_add d e,δ_add P.sa₁ P.sa₂,a₁,a₂,δ_slow_atom P.ends.left,
    δ_slow_atom P.ends.right,δ_mul (lift_reg P.se) P.H.wave.reg,δ_lift P.se]
  simp [arg,atom,lift,mode,slow,P.et]

end Family

end Layer

end RobustWave
