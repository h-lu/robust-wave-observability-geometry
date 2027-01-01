module

public import Solution.Lorentz

/-! Mixed derivatives for the product connection. In particular the spatial metric does not acquire a time derivative. -/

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

theorem dot_symm (B : Body d X) (a g : ℝ × X → ℝ) (z : ℝ × X) :
    dot B a g z = dot B g a z := gradDot_symm _ _ _ _

theorem dot_dt (B : Body d X) (ha : Reg d a) (hg : Reg d g) (z : ℝ × X) :
    dt (dot B a g) z = dot B a (dt g) z + dot B (dt a) g z := by
  let c := chartAt (Vec d) z.2
  let y := c z.2
  let A (i j : Fin d) := (metric B z.2 y)⁻¹ i j
  have hy := mem_chart_target (Vec d) z.2
  have hh (i j : Fin d) := ((dt_spatialDiff hg hy z.1 (axis j)).const_mul (A i j)).mul
    (dt_spatialDiff ha hy z.1 (axis i))
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hh i j
  simp only [Finset.sum_add_distrib] at hs
  simp only [dt,dot,gradDot,chartGrad,sharp,map_sum,map_smul,smul_eq_mul]
  exact hs.deriv

theorem dot_sub (B : Body d X) (ha : Reg d a) (hg : Reg d g) (r : ℝ × X → ℝ) (z : ℝ × X) :
    dot B (a-g) r z = dot B a r z - dot B g r z := by
  let c := chartAt (Vec d) z.2
  have h := mem_chart_source (Vec d) z.2
  have hd := (((field_reg_at h (space_reg ha z.1 z.2)).differentiableAt (by simp)).hasFDerivAt.sub
    ((field_reg_at h (space_reg hg z.1 z.2)).differentiableAt (by simp)).hasFDerivAt).fderiv
  exact DFunLike.congr_fun hd (chartGrad B z.2 ((fun x ↦ r (z.1,x)) ∘ c.symm) (c z.2))

theorem dot_G (hB : Admissible B) (ha : Reg d a) (hg : Reg d g) (r : ℝ × X → ℝ) (z : ℝ × X) :
    dot B (G B a g) r z = dot B (dot B a g) r z -
      (dt a z * dot B (dt g) r z + dt g z * dot B (dt a) r z) := by
  refine (dot_sub B (dot_reg hB ha hg) ((dt_reg ha).mul (dt_reg hg)) r z).trans ?_
  exact congrArg (_ - ·) (gradDot_mul B (space_reg (dt_reg ha) z.1)
    (space_reg (dt_reg hg) z.1) (fun x ↦ r (z.1,x)) z.2)

theorem G_dt (hB : Admissible B) (ha : Reg d a) (hg : Reg d g) (z : ℝ × X) :
    dt (G B a g) z = dot B a (dt g) z + dot B (dt a) g z -
      (dt (dt a) z * dt g z + dt a z * dt (dt g) z) := by
  have he := ((time_hasDeriv (dot_reg hB ha hg) z.1 z.2).sub
    ((time_hasDeriv (dt_reg ha) z.1 z.2).mul (time_hasDeriv (dt_reg hg) z.1 z.2))).deriv
  rw [← dot_dt B ha hg]
  exact he

end Lorentz

end RobustWave
