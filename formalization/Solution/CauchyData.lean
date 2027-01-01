module

public import Solution.Trajectory

/-! Exact initial displacement, velocity and signed residual for a smooth Dirichlet trajectory. With our sign the source component is Δu − u″. -/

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

abbrev timeVol (b : ℝ) := (volume : Measure ℝ).restrict (J b)

omit [NormedSpace ℝ E] in
theorem memLp_time {g : ℝ → E} (hg : Continuous g) (b : ℝ) : MemLp g 2 (timeVol b) := by
  have : IsFiniteMeasure (timeVol b) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  obtain ⟨K,hK⟩ := isCompact_Icc (a := -b) (b := b) |>.exists_bound_of_continuousOn hg.continuousOn
  exact (memLp_top_of_bound (μ := timeVol b) hg.aestronglyMeasurable K
    ((ae_restrict_mem measurableSet_Icc).mono hK)).mono_exponent le_top

def Core.lapLin (hB : Admissible B) (n : ℕ) :=
  valL hB n - shift hB n

theorem Core.lapLin_apply (u : Core hB n) : lapLin hB n u = u.lapL := by
  change valL hB n u - (valL hB n u - u.lapL) = _
  abel

abbrev CauchyData (hB : Admissible B) (b : ℝ) (n : ℕ) :=
  H₀ hB n × Lp (Vec n) 2 B.vol ×
    Lp (Lp (Vec n) 2 B.vol) 2 (Measure.restrict (volume : Measure ℝ) (J b))

namespace Traj
variable (f g : Traj hB n)

theorem Y_cont (b : ℝ) : ContinuousOn f.Y (J b) :=
  Core.embed_continuousOn (f := fun t ↦ atTime hB n t f) f.reg (fun _ _ ↦ rfl)

omit [IsManifold (Iₑ d) ∞ X] [SecondCountableTopology X] in
theorem U_cont : Continuous f.U := by
  have := hB.volumeFacts.finite
  exact lp_continuous_of_joint hB.2.1 hB.volumeFacts.ae_mem f.reg.continuous
    (fun t ↦ (f.U_ae t).symm)

omit [SecondCountableTopology X] in
theorem P_cont : Continuous f.P := (diff hB n f).U_cont

omit [SecondCountableTopology X] in
theorem source_cont : Continuous f.source := by
  have := hB.volumeFacts.finite
  exact lp_continuous_of_joint hB.2.1 hB.volumeFacts.ae_mem (hB.waveOp_reg f.reg).continuous.neg
    (fun t ↦ (f.source_ae t).symm)

theorem source_eq (t : ℝ) :
    f.source t = lapLin hB n (atTime hB n t f) -
      valL hB n (atTime hB n t (diff hB n (diff hB n f))) := by
  rw [lapLin_apply]
  rfl

@[simp] theorem source_add : (f+g).source = f.source + g.source := by
  ext1 t
  simp only [Pi.add_apply,source_eq,map_add]
  abel

@[simp] theorem source_smul (r : ℝ) : (r • f).source = r • f.source := by
  ext1 t
  simp only [Pi.smul_apply,source_eq,map_smul,smul_sub]

def data (hB : Admissible B) (b : ℝ) (n : ℕ) : Traj hB n →ₗ[ℝ] CauchyData hB b n where
  toFun f := (f.Y (-b),f.P (-b),(memLp_time f.source_cont b).toLp f.source)
  map_add' f g := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (f+g).Y (-b) = f.Y (-b) + g.Y (-b)
      rw [Y,map_add,map_add]
      rfl
    · change (f+g).P (-b) = f.P (-b) + g.P (-b)
      rw [P,map_add,U,map_add,map_add]
      rfl
    apply Lp.ext
    exact (memLp_time (f+g).source_cont b).coeFn_toLp.trans
      ((Filter.EventuallyEq.of_eq (source_add f g)).trans
        (((memLp_time f.source_cont b).coeFn_toLp.add
          (memLp_time g.source_cont b).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' r f := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (r • f).Y (-b) = r • f.Y (-b)
      rw [Y,map_smul,map_smul]
      rfl
    · change (r • f).P (-b) = r • f.P (-b)
      rw [P,map_smul,U,map_smul,map_smul]
      rfl
    apply Lp.ext
    exact (memLp_time (r • f).source_cont b).coeFn_toLp.trans
      ((Filter.EventuallyEq.of_eq (source_smul f r)).trans
        (((memLp_time f.source_cont b).coeFn_toLp.const_smul r).symm.trans
          (Lp.coeFn_smul _ _).symm))

theorem data_ae (b : ℝ) : (data hB b n f).2.2 =ᵐ[timeVol b] f.source :=
  (memLp_time f.source_cont b).coeFn_toLp

end Traj

end RobustWave
