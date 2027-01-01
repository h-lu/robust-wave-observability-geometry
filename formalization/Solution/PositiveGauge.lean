module

public import Solution.WallFactor

/-! An explicit real background and positive quotient for any smooth prescribed exponent. -/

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

def amend := Dirichlet.psi B r * ((1/2:ℝ) • box B r + G B f r)
def exponent := f - r * amend B r f
def value := Real.exp ∘ exponent B r f
def background := box B (exponent B r f) + Q B (exponent B r f) +
   (2:ℝ) • (r * amend B r f - G B (amend B r f) r)
end

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem positive (B : Body d X) (r f : ℝ × X → ℝ) (z : ℝ × X) :
    0 < value B r f z := Real.exp_pos _

theorem regular (hB : Admissible B) (hr : Loc d r z) (hn : Dirichlet.denom B r z ≠ 0)
    (hf : Loc d f z) :
    Loc d (amend B r f) z ∧ Loc d (exponent B r f) z ∧
      Loc d (value B r f) z ∧ Loc d (background B r f) z := by
  have ha : Loc d (amend B r f) z :=
    (Dirichlet.local_psi hB hr hn).mul (((hr.wave hB).smul _).add (hf.form hr hB))
  have hh : Loc d (exponent B r f) z := hf.sub (hr.mul ha)
  exact ⟨ha,hh,hh.post Real.contDiff_exp,((hh.wave hB).add (hh.quad hB)).add
    (((hr.mul ha).sub (ha.form hr hB)).smul _)⟩

theorem cancel (hB : Admissible B) (hr : Loc d r z) (hn : Dirichlet.denom B r z ≠ 0)
    (hf : Loc d f z) :
    box B r z + 2 * G B (exponent B r f) r z =
    r z * (2 * (r z * amend B r f z - G B (amend B r f) r z)) := by
  have ha := (regular hB hr hn hf).1
  have he : (Q B r z + r z^2) * amend B r f z = (1/2:ℝ) * box B r z + G B f r z := by
    change Dirichlet.denom B r z * ((Dirichlet.denom B r z)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ hn]
    rfl
  rw [exponent,hf.sub_form (hr.mul ha),hr.mul_form ha]
  unfold Q at he
  linear_combination -2 * he

theorem exact (hB : Admissible B) (hr : Loc d r z) (hn : Dirichlet.denom B r z ≠ 0)
    (hf : Loc d f z) :
    defect B (r * value B r f) (background B r f) z = 0 := by
  obtain ⟨_,ha,hu,_⟩ := regular hB hr hn hf
  simp only [defect,Pi.sub_apply]
  rw [hr.mul_wave hu,G_symm B r]
  unfold value background
  rw [ha.exp_form,ha.exp_wave]
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Q]
  linear_combination Real.exp (exponent B r f z) * cancel hB hr hn hf

theorem rates (hB : Admissible B) (hr : Loc d r T.limit)
    (hn : Dirichlet.denom B r T.limit ≠ 0) (hf : Jets T 0 false F) :
    Jets T 0 false (fun i ↦ exponent B r (F i)) ∧
    Jets T 0 false (fun i ↦ background B r (F i)) := by
  have ht := Jets.fixed T hr
  have ha : Jets T 0 false (fun i ↦ amend B r (F i)) :=
    (Jets.fixed T (Dirichlet.local_psi hB hr hn)).mul
      (((ht.wave hB).smul _).add (hf.form ht hB))
  have hh := hf.sub (ht.mul ha)
  exact ⟨hh,((hh.wave hB).add (hh.quad hB)).add (((ht.mul ha).sub (ha.form ht hB)).smul _)⟩

end Core

end Lorentz.Repair

end RobustWave
