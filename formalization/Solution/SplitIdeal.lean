module

public import Solution.AdjugateJets

/-! Repair for a defect with any smooth representation in the four-generator ideal. -/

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


structure Parts (X : Type*) where
  left : ℝ × X → ℝ
  right : ℝ × X → ℝ
  a : ℝ × X → ℝ
  c : ℝ × X → ℝ

def factors (B : Body d X) (r w h e : ℝ × X → ℝ) : Parts X where
  left := e * div₁ B r w h
  right := e * div₂ B r w h
  a := (-1/2:ℝ) • (e * div₃ B r w h)
  c := (-1/2:ℝ) • (e * div₄ B r w h)

namespace Parts

variable (D' : Parts X) (B : Body d X) (g V : ℝ × X → ℝ)
def Valid (z : ℝ × X) := defect B g V z + 2 * D'.a z * S B g z + 2 * D'.c z * Z B g z =
    D'.left z * g z + D'.right z * Q B g z

def term₁ := D'.left + D'.a * box B (Q B g) +
  Q B g * box B D'.a + (2:ℝ) • G B D'.a (Q B g)

def term₂ := D'.right + D'.a * defect B g V + (2:ℝ) • G B D'.a g +
    (2:ℝ) • (D'.c * box B (Q B g)) + Q B g * (box B D'.c - V * D'.c) +
    (4:ℝ) • G B D'.c (Q B g)

def jacobian := det B g D'.a D'.c
def preliminary := adjust B g D'.a D'.c
def solve₁ := (D'.term₂ B g V * m21 B g D'.a D'.c - D'.term₁ B g * m22 B g D'.a D'.c) /
  D'.jacobian B g
def solve₂ := (1/2:ℝ) • ((D'.term₁ B g * m12 B g D'.c - D'.term₂ B g V * m11 B g D'.a) /
  D'.jacobian B g)
def solution := lift (D'.preliminary B g) (D'.solve₂ B g V)
def change := offset B (D'.preliminary B g) (D'.solve₁ B g V) (D'.solve₂ B g V)

variable {D' : Parts X} {B : Body d X} {g V : ℝ × X → ℝ}

theorem valid_factors (hB : Admissible B) (hr : Loc d r z) (hw : Loc d w z)
    (hp : h z ≠ 0) (hs : size B w h z ≠ 0) (he : defect B (r*w) V z = r z^10 * e z) :
    (factors B r w h e).Valid B (r*w) V z := by
  rw [Valid,he]
  simp only [factors,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  have hd := divided_sum hB hr hw hp hs
  simp only [Pi.mul_apply] at hd
  linear_combination -e z * hd

theorem Valid.ideal (hD : D'.Valid B g V z) (hB : Admissible B)
    (hg : Loc d g z) (ha : Loc d D'.a z) (hc : Loc d D'.c z) :
    defect B (D'.preliminary B g) V z =
      D'.term₁ B g z * g z + D'.term₂ B g V z * Q B g z := by
  rw [preliminary,expansion hB hg ha hc,hD]
  simp only [term₁,term₂,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem invert {p q r s t₁ t₂ D E F x y : ℝ} (hd : p*s-q*r ≠ 0)
    (e₁ : E = p*x + q*y) (e₂ : F = r*x + s*y) (he : D = t₁*x + t₂*y) :
    D + ((t₂*r-t₁*s)/(p*s-q*r))*E +
      2 * (1/2 * ((t₁*q-t₂*p)/(p*s-q*r))) * F = 0 := by
  rw [e₁,e₂,he]
  generalize hx : p*s-q*r = m at hd ⊢
  field_simp
  rw [← hx]
  ring

theorem Valid.adjusted (hD : D'.Valid B g V z) (hB : Admissible B)
    (hg : Loc d g z) (ha : Loc d D'.a z) (hc : Loc d D'.c z) (hd : D'.jacobian B g z ≠ 0) :
    defect B (D'.preliminary B g) V z + D'.solve₁ B g V z * D'.preliminary B g z +
      2 * D'.solve₂ B g V z * Q B (D'.preliminary B g) z = 0 :=
  invert hd (row₁ B g D'.a D'.c z) (row₂ hB hg ha hc) (hD.ideal hB hg ha hc)

end Parts

end Lorentz.Repair

end RobustWave
