module

public import Solution.DefectLimit
public import Solution.TraceExistence

/-! The observation integrals for smooth trajectories converge on arbitrary subsets, using the gradient length and the genuine Green trace. -/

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
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b
open Traj
namespace Lorentz
variable {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

def eMass (B : Body d X) (b : ℝ) (w q : ℝ × X → Vec n) (g : ℝ × X → ℝ)
    (R : Set (ℝ × X)) :=
  let m := (slab B.vol b).restrict R
  l2 m w^2 + l2 m q^2 + l2 m g^2

omit [IsManifold (Iₑ d) ∞ X] in
theorem mass_weak (f : Traj hB n) (R : Set (ℝ × X)) :
    mass B b false f.field R = l2 ((μ).restrict R) f.field^2 := by
  rw [l2_sq ((hB.cont_path f.reg.continuous b).1.restrict R)]
  simp [mass,volumeDensity]

theorem mass_energy (f : Traj hB n) (R : Set (ℝ × X)) :
    mass B b true f.field R = eMass B b f.field (dt f.field) (gradLength B f.field) R := by
  have hw := (hB.cont_path f.reg.continuous b).1.restrict R
  have hp := (hB.cont_path (dt_reg f.reg).continuous b).1.restrict R
  have hg := (hB.cont_path (hB.gradLength_continuous f.reg) b).1.restrict R
  simp only [mass,volumeDensity,ite_true,eMass,l2_sq hw,l2_sq hp,l2_sq hg,
    Real.norm_eq_abs,sq_abs,add_assoc]
  rw [integral_add hw.norm.integrable_sq (hp.norm.integrable_sq.fun_add hg.integrable_sq),
    integral_add hp.norm.integrable_sq hg.integrable_sq]

theorem mass_wall (f : Traj hB n) (R : Set (ℝ × X)) :
    normalMass B b R f.field = l2 ((ν).restrict R) (traceD B f.field)^2 :=
  (l2_sq ((hB.traceD_memLp f.reg b).restrict R)).symm

theorem limit_weak (hB : Admissible B) (hV : InBall B b M A)
    (hM : 0 ≤ M) (h : Weak B b A w v) :
    ∃ f : ℕ → Traj hB n, (∀ R, Tendsto (fun j ↦ mass B b false (f j).field R)
        atTop (𝓝 (l2 ((μ).restrict R) w^2))) ∧
      (∀ R, Tendsto (fun j ↦ cost B b false R ∅ M (f j).field)
        atTop (𝓝 (l2 ((μ).restrict R) w^2))) := by
  have := hB.volumeFacts.finite
  obtain ⟨U,Z,F,hF,_⟩ := h.hilbert hB hV hM
  obtain ⟨f,hf,hg⟩ := hF.toWeakSystem.approximate
  have hw (j) := (hB.cont_path (f j).reg.continuous b).1
  have hl := slab_limit hw h.1.1 (fun j t _ ↦ ((f j).U_ae t).symm) hF.repr hf
  have hR (R) : Tendsto (fun j ↦ mass B b false (f j).field R)
      atTop (𝓝 (l2 ((μ).restrict R) w^2)) := by
    simp_rw [mass_weak]
    exact (restriction_limit hw h.1.1 hl R).pow 2
  refine ⟨f,hR,fun R ↦ ?_⟩
  simpa [cost,normalMass] using (hR R).add (defect_limit hF hV h.1.1 hM hg hl)

end Lorentz

end RobustWave
