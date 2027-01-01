module

public import Solution.DividedJets

/-! A weighted Bézout identity for the tenth power of the wall factor, including its zero set. -/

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


section
variable (B : Body d X) (r w h : ℝ × X → ℝ)

def dc := r^4 * gc B w h - gd B w h * z₃ B r w
def db := r^7 * gb B w h - r^3 * gd B w h * z₂ B r w - dc B r w h * s₂ B r w
def da := r^9 * ga B w h - r^5 * gd B w h * z₁ B r w -
  r^2 * dc B r w h * s₁ B r w - db B r w h * q₁ B r w

def div₁ := da B r w h
def div₂ := r * db B r w h
def div₃ := r^3 * dc B r w h
def div₄ := r^6 * gd B w h
end

theorem divided_sum (hB : Admissible B) (hr : Loc d r z) (hw : Loc d w z)
    (hp : h z ≠ 0) (hs : Repair.size B w h z ≠ 0) :
    div₁ B r w h z * (r*w) z + div₂ B r w h z * Q B (r*w) z +
      div₃ B r w h z * S B (r*w) z + div₄ B r w h z * Z B (r*w) z = r z^10 := by
  rw [multiply_Q hr hw,multiply_S hB hr hw,multiply_Z hB hr hw]
  simp only [div₁,div₂,div₃,div₄,da,db,dc,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  linear_combination (r z ^ 10) * dual_sum hp hs

theorem Local.divided (hr : Loc d r z) (hw : Loc d w z) (hh : Loc d h z) (hB : Admissible B)
    (hp : h z ≠ 0) (hs : Repair.size B w h z ≠ 0) :
    Loc d (div₁ B r w h) z ∧ Loc d (div₂ B r w h) z ∧ Loc d (div₃ B r w h) z ∧
      Loc d (div₄ B r w h) z := by
  have hq := hw.quad hB
  have h₁ := hw.dual hw hh hB hp hs 1
  have h₂ := hq.dual hw hh hB hp hs 2
  have h₃ := (hw.form hq hB).dual hw hh hB hp hs 3
  have h₄ := (hq.quad hB).dual hw hh hB hp hs 4
  have ha := hr.q₁ hw hB
  have hqg := (hr.mul hw).quad hB
  have hl := ha.add ((hr.mul (hr.form hw hB)).smul 2)
  have hsw := ha.form hw hB
  have hsa := (hr.mul hsw).add (hqg.form hr hB)
  have hsb := hr.mul hl
  have hzc := ((hr.pow 2).mul ha).smul 2
  have hzb := (((hr.pow 2).mul ((hr.mul (hr.form hq hB)).smul 2)).add (ha.mul hl)).add
    ((hr.mul (hr.form hqg hB)).smul 2)
  have hza := (((hr.pow 2).mul (ha.form hq hB)).add (ha.mul hsw)).add (ha.form hqg hB)
  have hc : Loc d (dc B r w h) z := ((hr.pow 4).mul h₃).sub (h₄.mul hzc)
  have hb : Loc d (db B r w h) z :=
    (((hr.pow 7).mul h₂).sub (((hr.pow 3).mul h₄).mul hzb)).sub (hc.mul hsb)
  exact ⟨((((hr.pow 9).mul h₁).sub (((hr.pow 5).mul h₄).mul hza)).sub
    (((hr.pow 2).mul hc).mul hsa)).sub (hb.mul ha),hr.mul hb,(hr.pow 3).mul hc,(hr.pow 6).mul h₄⟩


theorem Jets.divided (hr : Jets T 0 false R₀) (hw : Jets T 1 false F) (hh : Jets T 1 false H)
    (hB : Admissible B) (hp : UnitAt W 1 (T.get H))
    (hs : UnitAt W 0 (T.get fun i ↦ Repair.size B (F i) (H i))) :
    Jets T (-1) false (fun i ↦ div₁ B (R₀ i) (F i) (H i)) ∧
    Jets T (-2) false (fun i ↦ div₂ B (R₀ i) (F i) (H i)) ∧
    Jets T (-3) false (fun i ↦ div₃ B (R₀ i) (F i) (H i)) ∧
    Jets T (-4) false (fun i ↦ div₄ B (R₀ i) (F i) (H i)) := by
  have hq := hw.quad hB
  have hdu := hw.dual hh hp hB hs
  have h₁ := hdu 1 hw
  have h₂ := hdu 2 hq
  have h₃ := hdu 3 (hw.form hq hB)
  have h₄ := hdu 4 (hq.quad hB)
  have ha := ((hr.mul (hr.form hw hB)).smul 2).add (hw.mul (hr.quad hB))
  have hqg := (hr.mul hw).quad hB
  have hl := ha.add ((hr.mul (hr.form hw hB)).smul 2)
  have hsw := ha.form hw hB
  have hsa := (hr.mul hsw).add (hqg.form hr hB)
  have hsb := hr.mul hl
  have hzc := ((hr.pow 2).mul ha).smul 2
  have hzb := (((hr.pow 2).mul ((hr.mul (hr.form hq hB)).smul 2)).add (ha.mul hl)).add
    ((hr.mul (hr.form hqg hB)).smul 2)
  have hza := (((hr.pow 2).mul (ha.form hq hB)).add (ha.mul hsw)).add (ha.form hqg hB)
  have hc : Jets T (-3) false (fun i ↦ dc B (R₀ i) (F i) (H i)) := ((hr.pow 4).mul h₃).sub (h₄.mul hzc)
  have hb : Jets T (-2) false (fun i ↦ db B (R₀ i) (F i) (H i)) :=
    (((hr.pow 7).mul h₂).sub (((hr.pow 3).mul h₄).mul hzb)).sub (hc.mul hsb)
  exact ⟨((((hr.pow 9).mul h₁).sub (((hr.pow 5).mul h₄).mul hza)).sub
    (((hr.pow 2).mul hc).mul hsa)).sub (hb.mul ha),hr.mul hb,(hr.pow 3).mul hc,(hr.pow 6).mul h₄⟩

end Lorentz.Repair

end RobustWave
