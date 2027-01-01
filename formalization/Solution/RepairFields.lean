module

public import Solution.GermRules

/-! Four real generators, weighted right inverse, and field before the exponential change. Section 6, equations (generators), (repair), (ideal), (T). -/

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

namespace Repair
variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

section
variable (B : Body d X) (g h V a c f : ℝ × X → ℝ)

def Q := G B g g
def S := G B g (Q B g)
def Z := G B (Q B g) (Q B g)
def defect := box B g - V * g
def size := (g/h)^2 + (Q B g/h^2)^2 + (S B g/h^3)^2 + (Z B g/h^4)^2
def dual (m : ℕ) := (f/h^m) / (h^m * size B g h)

def ga := dual B g h g 1
def gb := dual B g h (Q B g) 2
def gc := dual B g h (S B g) 3
def gd := dual B g h (Z B g) 4

def coefA := (-1/2 : ℝ) • (defect B g V * gc B g h)
def coefB := (-1/2 : ℝ) • (defect B g V * gd B g h)

def adjust := g + a * (g * Q B g) + c * (Q B g * Q B g)
def first := defect B g V * ga B g h + a * box B (Q B g) +
    Q B g * box B a + (2 : ℝ) • G B a (Q B g)
def second := defect B g V * gb B g h + a * defect B g V + (2 : ℝ) • G B a g +
    (2 : ℝ) • (c * box B (Q B g)) + Q B g * (box B c - V * c) + (4 : ℝ) • G B c (Q B g)

def linOne := a * G B (Q B g) f + Q B g * G B a f
def linTwo := a * G B g f + (2 : ℝ) • (c * G B (Q B g) f) + Q B g * G B c f

def m11 := 1 + a * Q B g
def m12 := c * Q B g
def m21 := linOne B g a (adjust B g a c) + linOne B g a g
def m22 := 1 + (linTwo B g a c (adjust B g a c) + linTwo B g a c g)
def det := m11 B g a * m22 B g a c - m12 B g c * m21 B g a c

def alpha := (second B g h V a c * m21 B g a c - first B g h V a * m22 B g a c) /
    det B g a c
def beta := (1/2 : ℝ) • ((first B g h V a * m12 B g c - second B g h V a c * m11 B g a) /
    det B g a c)
end

theorem Local.quad (hg : Loc d g z) (hB : Admissible B) : Loc d (Q B g) z :=
  hg.form hg hB

theorem Local.size (hg : Loc d g z) (hh : Loc d h z) (hB : Admissible B)
    (hp : h z ≠ 0) : Loc d (Repair.size B g h) z := by
  have hq := hg.quad hB
  have hn (j : ℕ) : (h^j) z ≠ 0 := pow_ne_zero j hp
  exact ((((hg.div hh hp).pow 2).add ((hq.div (hh.pow 2) (hn 2)).pow 2)).add
    (((hg.form hq hB).div (hh.pow 3) (hn 3)).pow 2)).add
    (((hq.form hq hB).div (hh.pow 4) (hn 4)).pow 2)

theorem Local.dual (hf : Loc d f z) (hg : Loc d g z) (hh : Loc d h z)
    (hB : Admissible B) (hp : h z ≠ 0) (hs : Repair.size B g h z ≠ 0) (m : ℕ) :
    Loc d (Repair.dual B g h f m) z := by
  have hn : (h^m) z ≠ 0 := pow_ne_zero m hp
  exact (hf.div (hh.pow m) hn).div ((hh.pow m).mul (hg.size hh hB hp)) (mul_ne_zero hn hs)

theorem Local.defect (hg : Loc d g z) (hV : Loc d V z) (hB : Admissible B) :
    Loc d (Repair.defect B g V) z :=
  (hg.wave hB).sub (hV.mul hg)

theorem Local.adjust (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z) (hB : Admissible B) :
    Loc d (Repair.adjust B g a c) z := by
  have hq := hg.quad hB
  exact (hg.add (ha.mul (hg.mul hq))).add (hc.mul (hq.mul hq))

theorem Local.linOne (hg : Loc d g z) (ha : Loc d a z) (hf : Loc d f z) (hB : Admissible B) :
    Loc d (Repair.linOne B g a f) z := by
  have hq := hg.quad hB
  exact (ha.mul (hq.form hf hB)).add (hq.mul (ha.form hf hB))

theorem Local.linTwo (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z) (hf : Loc d f z)
    (hB : Admissible B) : Loc d (Repair.linTwo B g a c f) z := by
  have hq := hg.quad hB
  exact ((ha.mul (hg.form hf hB)).add ((hc.mul (hq.form hf hB)).smul 2)).add
    (hq.mul (hc.form hf hB))

end Repair

end Lorentz

end RobustWave
