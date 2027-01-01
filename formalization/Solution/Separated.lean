module

public import Solution.TimeTensor
public import Solution.TrajectorySystem

/-! Data of a separated smooth wave as a tensor in the Bochner source space. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {F : ℝ → Lp (Vec n) 2 B.vol} {Z : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

namespace Traj
variable (f g : Traj hB n)

variable {c : ℝ → ℝ}

def separate (hc : ContDiff ℝ ∞ c) (u : Core hB n) : Traj hB n :=
  make hB (w := fun z ↦ c z.1 • u.rep z.2)
    ((hc.contMDiff.comp contMDiff_fst).smul (u.test.1.comp contMDiff_snd))
    (fun t x hx ↦ by rw [u.test.2 x hx,smul_zero])

variable (hc : ContDiff ℝ ∞ c) (u₀ : Core hB n)

omit [IsManifold (Iₑ d) ∞ X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] in
theorem atTime_separate (t : ℝ) :
    atTime hB n t (separate hc u₀) = c t • u₀ := rfl

omit [BorelSpace X] [T2Space X] [SecondCountableTopology X] in
theorem diff_separate :
    diff hB n (separate hc u₀) = separate (contDiff_infty_iff_deriv.mp hc).2 u₀ := by
  apply Traj.ext
  ext1 z
  exact (((hc.differentiable (by simp)) z.1).hasDerivAt.smul_const (u₀.rep z.2)).deriv

theorem Y_separate (t : ℝ) :
    (separate hc u₀).Y t = c t • embed hB n u₀ := by
  rw [Y,atTime_separate,map_smul]

omit [IsManifold (Iₑ d) ∞ X] [SecondCountableTopology X] in
theorem U_separate (t : ℝ) :
    (separate hc u₀).U t = c t • valL hB n u₀ := by
  rw [U,atTime_separate,map_smul]

omit [SecondCountableTopology X] in
theorem P_separate (t : ℝ) :
    (separate hc u₀).P t = deriv c t • valL hB n u₀ := by
  rw [P,diff_separate,U_separate]

theorem source_separate (t : ℝ) :
    (separate hc u₀).source t =
      c t • u₀.lapL - deriv (deriv c) t • valL hB n u₀ := by
  rw [source_eq,atTime_separate,map_smul,lapLin_apply,diff_separate,diff_separate,
    atTime_separate,map_smul]

def profile (b : ℝ) (hc : ContDiff ℝ ∞ c) (y : H) (v q : L) : CauchyData hB b n :=
  (c (-b) • y,deriv c (-b) • v,
    timeTensor b L (timeProfile b hc) q - timeTensor b L
      (timeProfile b (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hc).2).2) v)

theorem data_separate (b : ℝ) :
    data hB b n (separate hc u₀) =
      profile b hc (embed hB n u₀) (valL hB n u₀) u₀.lapL := by
  refine Prod.ext (Y_separate hc u₀ _) (Prod.ext (P_separate hc u₀ _) ?_)
  apply Lp.ext
  refine ((separate hc u₀).data_ae b).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
  filter_upwards [profile_ae (b := b) hc u₀.lapL,
    profile_ae (b := b) (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hc).2).2
      (valL hB n u₀)] with t ht ht'
  rw [source_separate,Pi.sub_apply,ht,ht']

end Traj

end RobustWave
