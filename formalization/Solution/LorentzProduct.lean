module

public import Solution.SpaceProduct
public import Solution.LorentzGreen

/-! Leibniz and chain identities for the time-dependent wave operator, invariant gradient pairing and boundary normal derivative. -/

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

variable {l : ℝ → ℝ}

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem dt_post (ha : Reg d a) (hl : ContDiff ℝ ∞ l) (z : ℝ × X) :
    dt (l ∘ a) z = deriv l (a z) * dt a z :=
  (((hl.differentiable (by simp) (a z)).hasDerivAt).comp z.1
    (time_hasDeriv ha z.1 z.2)).deriv

omit [MeasurableSpace X] in
theorem dt2_post (ha : Reg d a) (hl : ContDiff ℝ ∞ l) (z : ℝ × X) :
    dt (dt (l ∘ a)) z =
      deriv l (a z) * dt (dt a) z + deriv (deriv l) (a z) * (dt a z)^2 := by
  have h' : ContDiff ℝ ∞ (deriv l) := ContDiff.deriv' (by simpa using hl)
  have he : dt (l ∘ a) = (deriv l ∘ a)*dt a := funext (dt_post ha hl)
  rw [he,dt_mul (h'.contMDiff.comp ha) (dt_reg ha),dt_post ha h',Function.comp_apply]
  ring

omit [MeasurableSpace X] in
theorem dt2_mul (ha : Reg d a) (hg : Reg d g) (z : ℝ × X) :
    dt (dt (a*g)) z = a z * dt (dt g) z + g z * dt (dt a) z + 2 * dt a z * dt g z := by
  have he : dt (a*g) = dt a * g + a * dt g := funext (dt_mul ha hg)
  have hd := ((time_hasDeriv ((dt_reg ha).mul hg) z.1 z.2).add
    (time_hasDeriv (ha.mul (dt_reg hg)) z.1 z.2)).deriv
  rw [he]
  refine hd.trans ?_
  rw [dt_mul (dt_reg ha) hg,dt_mul ha (dt_reg hg)]
  ring

theorem dot_post (B : Body d X) (ha : Reg d a) (hl : ContDiff ℝ ∞ l)
    (g : ℝ × X → ℝ) (z : ℝ × X) :
    dot B (l ∘ a) g z = deriv l (a z) * dot B a g z := by
  let c := chartAt (Vec d) z.2
  let u := (fun x ↦ a (z.1,x)) ∘ c.symm
  have hx := mem_chart_source (Vec d) z.2
  have hu : ContDiffAt ℝ 2 u (c z.2) := (field_reg_at hx (space_reg ha z.1 _)).of_le (by simp)
  have hh := post_deriv (hl.contDiffAt.of_le (by simp)) hu
    (chartGrad B z.2 ((fun x ↦ g (z.1,x)) ∘ c.symm) (c z.2))
  rw [show u (c z.2) = a z by simp [u,c]] at hh
  exact hh

theorem G_post (B : Body d X) (ha : Reg d a) (hl : ContDiff ℝ ∞ l)
    (g : ℝ × X → ℝ) (z : ℝ × X) :
    G B (l ∘ a) g z = deriv l (a z) * G B a g z := by
  rw [G,G,dot_post B ha hl,dt_post ha hl]
  ring

theorem box_post (B : Body d X) (ha : Reg d a) (hl : ContDiff ℝ ∞ l) (z : ℝ × X) :
    box B (l ∘ a) z = deriv l (a z) * box B a z + deriv (deriv l) (a z) * G B a a z := by
  have hh : spaceLap B (l ∘ a) z =
      deriv l (a z) * spaceLap B a z + deriv (deriv l) (a z) * dot B a a z :=
    lap_post B (space_reg ha z.1) hl z.2
  rw [box,box,G,hh,dt2_post ha hl]
  ring

theorem box_mul (B : Body d X) (ha : Reg d a) (hg : Reg d g) (z : ℝ × X) :
    box B (a*g) z = a z * box B g z + g z * box B a z + 2 * G B a g z := by
  have hh : spaceLap B (a*g) z =
      a z * spaceLap B g z + g z * spaceLap B a z + 2 * dot B a g z :=
    lap_mul B (space_reg ha z.1) (space_reg hg z.1) z.2
  rw [box,box,box,G,hh,dt2_mul ha hg]
  ring

theorem trace_mul (B : Body d X) (ha : Reg d a) (hg : Reg d g) (z : ℝ × X) :
    traceD B (a*g) z = a z * traceD B g z + g z * traceD B a z :=
  normalD_mul B (space_reg ha z.1) (space_reg hg z.1) z.2

end Lorentz

end RobustWave
