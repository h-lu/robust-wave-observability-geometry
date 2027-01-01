module

public import Solution.DividedStability

/-! A local Dirichlet real scalar wave from an approximate solution, using only finite differentiation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w u' v : ℝ × X → ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D R₀ D₀ E₀ W₀ : Family ι X}

variable {T : Track d X W}


namespace Dirichlet

section
variable (B : Body d X) (r w h V : ℝ × X → ℝ)

def denom := Q B r + r^2
def psi := (denom B r)⁻¹
def prepared := descend B r (psi B r) V w 10
def trial := r * (prepared B r w V).1
def parts := factors B r (prepared B r w V).1 h (prepared B r w V).2
def jacobian := (parts B r w h V).jacobian B (trial B r w V)
def solve := (parts B r w h V).solution B (trial B r w V) V
def shift := (parts B r w h V).change B (trial B r w V) V

structure Ready (z : ℝ × X) : Prop where
  wall : Loc d r z
  nondeg : denom B r z ≠ 0
  quotient : Loc d w z
  weight : Loc d h z
  positive : h z ≠ 0
  background : Loc d V z
  lower : size B (prepared B r w V).1 h z ≠ 0
  invert : jacobian B r w h V z ≠ 0

end

theorem local_psi (hB : Admissible B) (hr : Loc d r z) (hn : denom B r z ≠ 0) :
    Loc d (psi B r) z :=
  ((hr.quad hB).add (hr.pow 2)).inv hn

namespace Ready

variable (hD : Ready B r w h V z)
include hD

theorem stage (hB : Admissible B) :
    let j := prepared B r w V
    Loc d j.1 z ∧ Loc d j.2 z ∧ defect B (r*j.1) V z = r z^10 * j.2 z := by
  apply descend_valid hB hD.wall (local_psi hB hD.wall hD.nondeg) hD.background hD.quotient
  exact mul_inv_cancel₀ hD.nondeg

theorem regular (hB : Admissible B) : Parts.Regular d (parts B r w h V) z :=
  Parts.regular_factors hB hD.wall (hD.stage hB).1 hD.weight (hD.stage hB).2.1 hD.positive hD.lower

theorem equation (hB : Admissible B) :
    Loc d (solve B r w h V) z ∧ Loc d (shift B r w h V) z ∧
    box B (solve B r w h V) z = (V + shift B r w h V) z * solve B r w h V z := by
  have ⟨hw,_,he⟩ := hD.stage hB
  exact (hD.regular hB).exact hB (hD.wall.mul hw) hD.background hD.invert
    (Parts.valid_factors hB hD.wall hw hD.positive hD.lower he)

theorem nontrivial (hB : Admissible B) (hr : r z ≠ 0) :
    ¬ solve B r w h V =ᶠ[𝓝 z] 0 :=
  Parts.not_zero hB hD.wall (hD.stage hB).1 (hD.regular hB) hr hD.lower hD.invert V
end Ready

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem on_wall (B : Body d X) (hr : r z = 0) (w h V : ℝ × X → ℝ) :
    solve B r w h V z = 0 :=
  Parts.vanishes B hr _ _ _ _

end Dirichlet

end Lorentz.Repair

end RobustWave
