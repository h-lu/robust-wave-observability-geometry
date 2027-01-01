module

public import Solution.ConjugateGradient

/-! Pointwise commutator identity before integration. Moving the zeroth-order term into the error permits a constant real multiplier β and leaves four spacetime divergences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

def first (B : Body d X) (β : ℝ) (φ a : ℝ × X → ℝ) (z : ℝ × X) :=
  quad B φ a z + (β - box B φ z / 2) * G B a a z

def cubic (B : Body d X) (β : ℝ) (φ : ℝ × X → ℝ) (z : ℝ × X) :=
  quad B φ φ z - (β - box B φ z / 2) * G B φ φ z

def current (B : Body d X) (s β : ℝ) (φ a : ℝ × X → ℝ) (z : ℝ × X) :=
  (-4*s) * div B (G B φ a) a z + (2*s) * div B (G B a a) φ z +
    (-2*s^3) * div B (G B φ φ * a * a) φ z + (-4*β*s) * div B a a z

theorem current_reg (hB : Admissible B) (ha : Reg d a) (hp : Reg d φ) (s β : ℝ) :
    Reg d (current B s β φ a) := by
  have h₁ := div_reg hB (G_reg hB hp ha) ha
  have h₂ := div_reg hB (G_reg hB ha ha) hp
  have h₃ := div_reg hB (((G_reg hB hp hp).mul ha).mul ha) hp
  have h₄ := div_reg hB ha ha
  unfold current
  exact (((contMDiff_const.mul h₁).add (contMDiff_const.mul h₂)).add
    (contMDiff_const.mul h₃)).add (contMDiff_const.mul h₄)

set_option maxHeartbeats 550000 in
theorem commute (hB : Admissible B) (ha : Reg d a) (hp : Reg d φ) (s β : ℝ) (z : ℝ × X) :
    (S B s φ a z + T B s φ a z)^2 =
      (S B s φ a z + 2*β*s*a z)^2 + T B s φ a z^2 +
      4*s*first B β φ a z + 4*s^3*cubic B β φ z * a z^2 +
      current B s β φ a z - 4*β^2*s^2*a z^2 := by
  unfold current first cubic div quad S T
  rw [G_mul B ((G_reg hB hp hp).mul ha) ha,G_mul B (G_reg hB hp hp) ha,G_symm B a φ]
  simp only [Pi.mul_apply]
  ring

theorem bulk (hB : Admissible B) (hg : Reg d g) (hp : Reg d φ) (s β : ℝ) (z : ℝ × X) :
    let a := conj s φ g
    4*s*first B β φ a z + 4*s^3*cubic B β φ z * a z^2 + current B s β φ a z ≤
      2*e s (φ z)^2*box B g z^2 + (4*β^2 + 2*box B φ z^2)*s^2*a z^2 := by
  let a := conj s φ g
  have hh := commute hB (conj_reg hp hg s) hp s β z
  rw [conjugate B hp hg] at hh
  dsimp only
  linarith only [hh,sq_nonneg (S B s φ a z + 2*β*s*a z),sq_nonneg (T B s φ a z),
    sq_nonneg (e s (φ z) * box B g z - s * box B φ z * a z)]

end Lorentz

end RobustWave
