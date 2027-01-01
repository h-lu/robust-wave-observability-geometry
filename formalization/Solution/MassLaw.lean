module

public import Solution.AffineWave

/-! A smooth quadratic family of real potentials, with a smooth rescaled representative on every chart. -/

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


structure MassLaw (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Vec d) X] where
  base : ℝ × X → ℝ
  linear : ℝ × X → ℝ
  square : ℝ × X → ℝ
  reg : Reg d base
  reg₁ : Reg d linear
  reg₂ : Reg d square

namespace MassLaw
open Rays Waves
variable (A : MassLaw d X)
omit [MeasurableSpace X] [T2Space X]
def atMass (s : ℝ) := A.base + s • A.linear + s^2 • A.square

omit [IsManifold (Iₑ d) ∞ X] in
theorem regular (s : ℝ) : Reg d (A.atMass s) :=
  fun _ ↦ (((Local.of_reg A.reg).add ((Local.of_reg A.reg₁).smul s)).add
    ((Local.of_reg A.reg₂).smul (s^2))).reg

def free (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Vec d) X] : MassLaw d X :=
  ⟨0,0,1,contMDiff_const,contMDiff_const,contMDiff_const⟩

omit [IsManifold (Iₑ d) ∞ X] in
theorem free_eval (s : ℝ) : (free d X).atMass s = fun _ ↦ s^2 := by
  ext
  simp [atMass,free]

theorem rates (T : Track d X W) {a : ι → ℝ} (ha : Poly R a) :
    Jets T 0 false (fun i ↦ A.atMass (a i)) := by
  exact ((Jets.fixed T (Local.of_reg A.reg)).add (Jets.scaled T (Grade.plain ha W)
    (Local.of_reg A.reg₁))).add (Jets.scaled T (Grade.plain (ha.pow 2) W) (Local.of_reg A.reg₂))

theorem chart {z : Site d} (hz : z.2 ∈ (chartAt (Vec d) p).target) :
    ∃ V : Knobs × Site d → ℝ, ContDiff ℝ ∞ V ∧
      ∀ᶠ y in 𝓝 z, ∀ D : Beam d,
      V (D.knobs,y) = D.knobs.1^2 * localField p (A.atMass D.mass) y := by
  obtain ⟨f,hf,he⟩ := extend_germ (f:=localField p A.base)
    ((target_near hz).mono fun _ h ↦ local_regular h (A.reg _))
  obtain ⟨g,hg,he'⟩ := extend_germ (f:=localField p A.linear)
    ((target_near hz).mono fun _ h ↦ local_regular h (A.reg₁ _))
  obtain ⟨k,hk,he''⟩ := extend_germ (f:=localField p A.square)
    ((target_near hz).mono fun _ h ↦ local_regular h (A.reg₂ _))
  refine ⟨fun a ↦ a.1.1^2 * f a.2 + a.1.1*a.1.2 * g a.2 + a.1.2^2 * k a.2,by fun_prop,?_⟩
  filter_upwards [he,he',he''] with y hu hv hw D
  rw [hu,hv,hw]
  simp only [atMass,localField,Beam.knobs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring
end MassLaw

end Lorentz.Repair

end RobustWave
