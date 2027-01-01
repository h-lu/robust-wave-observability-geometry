module

public import Solution.MassLaw

/-! Exact affine and quadratic dependence of the positive core and its real background. -/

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


namespace Core
section
variable (B : Body d X) (r f : ℝ × X → ℝ)
def slopeA := Dirichlet.psi B r * G B f r
def slopeE := f - r * slopeA B r f
def slopeV := box B (slopeE B r f) + (2:ℝ) • G B (exponent B r 0) (slopeE B r f) +
   (2:ℝ) • (r * slopeA B r f - G B (slopeA B r f) r)
end

variable (hB : Admissible B) (hr : Reg d r) (hn : ∀ y, Dirichlet.denom B r y ≠ 0) (hf : Reg d f)

theorem amend_affine (B : Body d X) (r : ℝ × X → ℝ) (hf : Reg d f) (s : ℝ) :
    amend B r (s • f) = amend B r 0 + s • slopeA B r f := by
  ext z
  have h₀ : G B 0 r z = 0 := Local.constant_form B z r 0
  simp only [amend,slopeA,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₀,
    (Local.of_reg hf).scale_form]
  ring

theorem exponent_affine (B : Body d X) (r : ℝ × X → ℝ) (hf : Reg d f) (s : ℝ) :
    exponent B r (s • f) = exponent B r 0 + s • slopeE B r f := by
  ext z
  simp only [exponent,slopeE,amend_affine B r hf s,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  ring

include hB hr hn hf
theorem slope_local (z : ℝ × X) :
    Loc d (slopeA B r f) z ∧ Loc d (slopeE B r f) z ∧ Loc d (slopeV B r f) z := by
  have hr' : Loc d r z := Local.of_reg hr
  have hg := (regular hB hr' (hn z) (Local.const 0)).2.1
  have ha : Loc d (slopeA B r f) z :=
    (Dirichlet.local_psi hB hr' (hn z)).mul ((Local.of_reg hf).form hr' hB)
  have he : Loc d (slopeE B r f) z := (Local.of_reg hf).sub (hr'.mul ha)
  exact ⟨ha,he,((he.wave hB).add ((hg.form he hB).smul _)).add
    (((hr'.mul ha).sub (ha.form hr' hB)).smul _)⟩

def law (hB : Admissible B) (hr : Reg d r) (hn : ∀ y, Dirichlet.denom B r y ≠ 0)
    (hf : Reg d f) : MassLaw d X where
  base := background B r 0
  linear := slopeV B r f
  square := Q B (slopeE B r f)
  reg z := (regular hB (Local.of_reg hr) (hn z) (Local.const 0)).2.2.2.reg
  reg₁ z := (slope_local hB hr hn hf z).2.2.reg
  reg₂ z := ((slope_local hB hr hn hf z).2.1.quad hB).reg

theorem law_eval (s : ℝ) : (law hB hr hn hf).atMass s = background B r (s • f) := by
  ext z
  obtain ⟨ha,he,_,_⟩ := regular hB (Local.of_reg hr) (hn z) (show Loc d (0 : ℝ × X → ℝ) z from Local.const 0)
  obtain ⟨hk,hl,_⟩ := slope_local hB hr hn hf z
  change (background B r 0 + s • slopeV B r f + s^2 • Q B (slopeE B r f)) z = _
  unfold background slopeV
  simp only [exponent_affine B r hf s,amend_affine B r hf s,
    he.add_wave (hl.smul s),hl.scale_wave,he.affine_quad hl,ha.add_form (hk.smul s),
    hk.scale_form,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Core

end Lorentz.Repair

end RobustWave
