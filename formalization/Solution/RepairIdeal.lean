module

public import Solution.RepairFields

/-! The repair moves the defect into the ideal of the adjusted field and its Lorentz square, even through characteristic zeros. -/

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

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem dual_sum (hp : h z ≠ 0) (hs : size B g h z ≠ 0) :
    ga B g h z * g z + gb B g h z * Q B g z + gc B g h z * S B g z +
      gd B g h z * Z B g z = 1 := by
  have h₁ : size B g h z = (g z/h z)^2 + (Q B g z/h z^2)^2 + (S B g z/h z^3)^2 +
      (Z B g z/h z^4)^2 := rfl
  simp only [ga,gb,gc,gd,dual,Pi.div_apply,Pi.mul_apply,Pi.pow_apply]
  rw [← div_self hs]
  field_simp
  rw [h₁]
  field_simp

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem eliminate (hp : h z ≠ 0) (hs : size B g h z ≠ 0) (V : ℝ × X → ℝ) :
    defect B g V z + 2 * coefA B g h V z * S B g z + 2 * coefB B g h V z * Z B g z =
    defect B g V z * (ga B g h z * g z + gb B g h z * Q B g z) := by
  simp only [coefA,coefB,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  linear_combination -defect B g V z * dual_sum hp hs

theorem expansion (hB : Admissible B) (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z)
    (V : ℝ × X → ℝ) :
    defect B (adjust B g a c) V z =
      defect B g V z + 2 * a z * S B g z + 2 * c z * Z B g z +
      (a z * box B (Q B g) z + Q B g z * box B a z + 2 * G B a (Q B g) z) * g z +
      (a z * defect B g V z + 2 * G B a g z + 2 * c z * box B (Q B g) z +
       Q B g z * (box B c z - V z * c z) + 4 * G B c (Q B g) z) * Q B g z := by
  have hq := hg.quad hB
  unfold defect adjust S Z
  simp only [Pi.sub_apply, Pi.mul_apply,Pi.add_apply]
  rw [(hg.add (ha.mul (hg.mul hq))).add_wave (hc.mul (hq.mul hq)),
    hg.add_wave (ha.mul (hg.mul hq)),ha.mul_wave (hg.mul hq),hc.mul_wave (hq.mul hq),
    hg.mul_wave hq,hq.mul_wave hq, G_symm B a (g * Q B g),hg.mul_form hq,
    G_symm B c (Q B g * Q B g),hq.mul_form hq,
    G_symm B (Q B g) c,G_symm B (Q B g) a,G_symm B g a]
  simp only [Pi.mul_apply]
  ring

theorem ideal (hB : Admissible B) (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z)
    (hp : h z ≠ 0) (hs : size B g h z ≠ 0)
    (ea : a z = coefA B g h V z) (ec : c z = coefB B g h V z) :
    defect B (adjust B g a c) V z =
      first B g h V a z * g z + second B g h V a c z * Q B g z := by
  rw [expansion hB hg ha hc]
  simp only [first,second, Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  rw [ea,ec, eliminate hp hs]
  ring

theorem diff (hB : Admissible B) (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z)
    (r : ℝ × X → ℝ) :
    G B (adjust B g a c) r z = G B g r z +
      g z * linOne B g a r z + Q B g z * linTwo B g a c r z := by
  have hq := hg.quad hB
  rw [adjust,(hg.add (ha.mul (hg.mul hq))).add_form (hc.mul (hq.mul hq)),
    hg.add_form (ha.mul (hg.mul hq)),ha.mul_form (hg.mul hq),hc.mul_form (hq.mul hq),
    hg.mul_form hq,hq.mul_form hq]
  simp only [linOne,linTwo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem row₁ (B : Body d X) (g a c : ℝ × X → ℝ) (z : ℝ × X) :
    adjust B g a c z = m11 B g a z * g z + m12 B g c z * Q B g z := by
  simp only [adjust,m11,m12,Pi.add_apply,Pi.one_apply,Pi.mul_apply]
  ring

theorem row₂ (hB : Admissible B) (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z) :
    Q B (adjust B g a c) z = m21 B g a c z * g z + m22 B g a c z * Q B g z := by
  rw [Q,diff hB hg ha hc,G_symm B g (adjust B g a c),diff hB hg ha hc]
  simp only [m21,m22,Pi.add_apply,Pi.one_apply,Q]
  ring

private theorem eliminate₂ {p q r s t₁ t₂ D E F x y : ℝ} (hd : p*s-q*r ≠ 0)
    (e₁ : E = p*x + q*y) (e₂ : F = r*x + s*y) (he : D = t₁*x + t₂*y) :
    D + ((t₂*r-t₁*s)/(p*s-q*r))*E +
      2 * (1/2 * ((t₁*q-t₂*p)/(p*s-q*r))) * F = 0 := by
  rw [e₁,e₂,he]
  generalize hx : p*s-q*r = m at hd ⊢
  field_simp
  rw [← hx]
  ring

theorem corrected (hB : Admissible B) (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z)
    (hp : h z ≠ 0) (hs : size B g h z ≠ 0)
    (ea : a z = coefA B g h V z) (ec : c z = coefB B g h V z)
    (hd : det B g a c z ≠ 0) :
    defect B (adjust B g a c) V z + alpha B g h V a c z * adjust B g a c z +
      2 * beta B g h V a c z * Q B (adjust B g a c) z = 0 :=
  eliminate₂ hd (row₁ B g a c z) (row₂ hB hg ha hc) (ideal hB hg ha hc hp hs ea ec)

end Repair

end Lorentz

end RobustWave
