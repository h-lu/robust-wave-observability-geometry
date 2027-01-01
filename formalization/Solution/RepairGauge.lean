module

public import Solution.RepairIdeal

/-! The exponential gauge and its true local wave equation. The only inverses use the weight, sum of squares, and two-by-two determinant. -/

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

def lift (f c : ℝ × X → ℝ) := (Real.exp ∘ (c*f)) * f
def offset (B : Body d X) (f a c : ℝ × X → ℝ) :=
  -a + (2 : ℝ) • G B f c + box B (c*f) + Q B (c*f)

theorem gauge (hf : Loc d f z) (hc : Loc d c z)
    (he : defect B f V z + a z * f z + 2 * c z * Q B f z = 0) :
    box B (lift f c) z = (V + offset B f a c) z * lift f c z := by
  have hm := hc.mul hf
  unfold lift
  rw [(hm.post Real.contDiff_exp).mul_wave hf,hm.exp_form,hm.exp_wave,hc.mul_form hf B f,
    G_symm B c f]
  simp only [defect, Pi.sub_apply,Pi.mul_apply, Q] at he
  simp only [offset, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,smul_eq_mul,
    Q,Function.comp_apply, Pi.mul_apply]
  linear_combination Real.exp (c z * f z) * he

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Local.lift (hf : Loc d f z) (hc : Loc d c z) : Loc d (Repair.lift f c) z :=
  ((hc.mul hf).post Real.contDiff_exp).mul hf

theorem Local.offset (hf : Loc d f z) (ha : Loc d a z) (hc : Loc d c z) (hB : Admissible B) :
    Loc d (Repair.offset B f a c) z :=
  ((ha.neg.add ((hf.form hc hB).smul 2)).add ((hc.mul hf).wave hB)).add ((hc.mul hf).quad hB)

theorem inverse_local (hB : Admissible B) (hg : Loc d g z) (hh : Loc d h z)
    (hV : Loc d V z) (ha : Loc d a z) (hc : Loc d c z)
    (hp : h z ≠ 0) (hs : size B g h z ≠ 0) (hd : det B g a c z ≠ 0) :
    Loc d (alpha B g h V a c) z ∧ Loc d (beta B g h V a c) z := by
  have hq := hg.quad hB
  have hf := hg.defect hV hB
  have hw := hg.adjust ha hc hB
  have h₁ : Loc d (first B g h V a) z :=
    (((hf.mul (hg.dual hg hh hB hp hs 1)).add (ha.mul (hq.wave hB))).add
      (hq.mul (ha.wave hB))).add ((ha.form hq hB).smul 2)
  have h₂ : Loc d (second B g h V a c) z :=
    (((((hf.mul (hq.dual hg hh hB hp hs 2)).add (ha.mul hf)).add
      ((ha.form hg hB).smul 2)).add ((hc.mul (hq.wave hB)).smul 2)).add
      (hq.mul ((hc.wave hB).sub (hV.mul hc)))).add ((hc.form hq hB).smul 4)
  have h₁₁ : Loc d (m11 B g a) z := Local.one.add (ha.mul hq)
  have h₁₂ : Loc d (m12 B g c) z := hc.mul hq
  have h₂₁ : Loc d (m21 B g a c) z :=
    (hg.linOne ha hw hB).add (hg.linOne ha hg hB)
  have h₂₂ : Loc d (m22 B g a c) z :=
    Local.one.add ((hg.linTwo ha hc hw hB).add (hg.linTwo ha hc hg hB))
  have hm : Loc d (det B g a c) z := (h₁₁.mul h₂₂).sub (h₁₂.mul h₂₁)
  exact ⟨((h₂.mul h₂₁).sub (h₁.mul h₂₂)).div hm hd,
    (((h₁.mul h₁₂).sub (h₂.mul h₁₁)).div hm hd).smul _⟩

section
variable (B : Body d X) (g h V : ℝ × X → ℝ)
def prefield := adjust B g (coefA B g h V) (coefB B g h V)
def correction₁ := alpha B g h V (coefA B g h V) (coefB B g h V)
def correction₂ := beta B g h V (coefA B g h V) (coefB B g h V)
def jac := det B g (coefA B g h V) (coefB B g h V)
def field := lift (prefield B g h V) (correction₂ B g h V)
def shift := offset B (prefield B g h V) (correction₁ B g h V) (correction₂ B g h V)
end

theorem exact_local (hB : Admissible B) (hg : Loc d g z) (hh : Loc d h z)
    (hV : Loc d V z) (hp : h z ≠ 0) (hs : size B g h z ≠ 0) (hd : jac B g h V z ≠ 0) :
    Loc d (field B g h V) z ∧ Loc d (shift B g h V) z ∧
      box B (field B g h V) z = (V + shift B g h V) z * field B g h V z := by
  have hq := hg.quad hB
  have hf := hg.defect hV hB
  have ha : Loc d (coefA B g h V) z :=
    (hf.mul ((hg.form hq hB).dual hg hh hB hp hs 3)).smul _
  have hc : Loc d (coefB B g h V) z :=
    (hf.mul ((hq.form hq hB).dual hg hh hB hp hs 4)).smul _
  obtain ⟨hα,hβ⟩ := inverse_local hB hg hh hV ha hc hp hs hd
  have hw := hg.adjust ha hc hB
  exact ⟨hw.lift hβ,hw.offset hα hβ hB,
    gauge hw hβ (corrected (V := V) hB hg ha hc hp hs rfl rfl hd)⟩

end Repair

end Lorentz

end RobustWave
