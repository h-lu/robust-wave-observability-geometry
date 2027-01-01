module

public import Solution.WaveOperator
public import Solution.RellichGreen

/-! The Lorentzian pairing on differentials. We use the sign Δ − ∂ₜ² in the conjugation. The frozen Dynamics sign is unchanged. -/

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

def dot (B : Body d X) (a g : ℝ × X → ℝ) (z : ℝ × X) :=
  gradDot B (fun x ↦ a (z.1,x)) (fun x ↦ g (z.1,x)) z.2

def G (B : Body d X) (a g : ℝ × X → ℝ) (z : ℝ × X) :=
  dot B a g z - dt a z * dt g z

def power (B : Body d X) (a : ℝ × X → ℝ) (z : ℝ × X) :=
  dot B a a z + dt a z ^ 2

def box (B : Body d X) (a : ℝ × X → ℝ) (z : ℝ × X) :=
  spaceLap B a z - dt (dt a) z

def div (B : Body d X) (a g : ℝ × X → ℝ) (z : ℝ × X) :=
  a z * box B g z + G B a g z

def quad (B : Body d X) (a g : ℝ × X → ℝ) (z : ℝ × X) :=
  G B (G B a g) g z - G B (G B g g) a z / 2

theorem dot_reg (hB : Admissible B) (ha : Reg d a) (hg : Reg d g) :
    Reg d (dot B a g) := by
  intro z
  let c := chartAt (Vec d) z.2
  have he := mem_chart_source (Vec d) z.2
  have hy := c.map_source he
  let R (y : ℝ × Vec d) := sharp B z.2 y.2 (spatialDiff z.2 g y)
  have hr : ContDiffAt ℝ ∞ R (coord z.2 z) := by
    have hd := spatialDiff_reg hg (r := coord z.2 z) hy
    unfold R sharp
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (((hB.inverse_smooth hy i j).comp (coord (d := d) z.2 z) (f := Prod.snd)
        contDiffAt_snd).mul (hd.clm_apply contDiffAt_const)).smul contDiffAt_const
  let f (y : ℝ × Vec d) := spatialDiff z.2 a y (R y)
  have hf : ContDiffAt ℝ ∞ f (coord z.2 z) :=
    (spatialDiff_reg ha (r := coord z.2 z) hy).clm_apply hr
  have hh : ContMDiffAt (Iₛ d) Iᵣ ∞ f (coord z.2 z) := by
    simpa +instances only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
      using hf
  apply (hh.comp z (coord_regular he)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (c.open_source.eventually_mem he)] with w hw
  exact gradDot_chart B hw (space_reg ha w.1 _) (space_reg hg w.1 _)

theorem G_reg (hB : Admissible B) (ha : Reg d a) (hg : Reg d g) : Reg d (G B a g) :=
  (dot_reg hB ha hg).sub ((dt_reg ha).mul (dt_reg hg))

theorem power_reg (hB : Admissible B) (ha : Reg d a) : Reg d (power B a) := by
  unfold power
  simp_rw [sq]
  exact (dot_reg hB ha ha).add ((dt_reg ha).mul (dt_reg ha))

theorem box_reg (hB : Admissible B) (ha : Reg d a) : Reg d (box B a) :=
  (hB.spaceLap_reg ha).sub (dt_reg (dt_reg ha))

theorem div_reg (hB : Admissible B) (ha : Reg d a) (hg : Reg d g) : Reg d (div B a g) :=
  (ha.mul (box_reg hB hg)).add (G_reg hB ha hg)

theorem G_symm (B : Body d X) (a g : ℝ × X → ℝ) (z : ℝ × X) : G B a g z = G B g a z := by
  rw [G,G,dot,dot,gradDot_symm,mul_comm]

theorem power_nonneg (B : Body d X) (a : ℝ × X → ℝ) (z : ℝ × X) :
    0 ≤ power B a z := add_nonneg (gradDot_self_nonneg _ _ _) (sq_nonneg _)

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem dt_mul (ha : Reg d a) (hg : Reg d g) (z : ℝ × X) :
    dt (a*g) z = dt a z * g z + a z * dt g z :=
  ((time_hasDeriv ha z.1 z.2).mul (time_hasDeriv hg z.1 z.2)).deriv

theorem G_mul (B : Body d X) (ha : Reg d a) (hg : Reg d g) (r : ℝ × X → ℝ) (z : ℝ × X) :
    G B (a*g) r z = a z * G B g r z + g z * G B a r z := by
  have hh : dot B (a*g) r z = a z * dot B g r z + g z * dot B a r z :=
    gradDot_mul B (space_reg ha z.1) (space_reg hg z.1) _ _
  rw [G,G,G,hh,dt_mul ha hg]
  ring

end Lorentz

end RobustWave
