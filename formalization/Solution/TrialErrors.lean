module

public import Solution.PotentialEvolution
public import Solution.ReachLimits

/-! Zero-data stability in the energy norm and the full normal trace norm for a time-dependent bounded multiplier and an independent residual. -/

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
variable {Y' : ℝ → H₀ hB n} {P' F' R : ℝ → Lp (Vec n) 2 B.vol}
    {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

def rootDuration (b : ℝ) := l2 (timeVol b) (fun _ ↦ (1 : ℝ))
def errScale (b M : ℝ) := 2*Real.exp (9 * Real.sqrt (1+M)*b)

theorem rootDuration_nonneg (b : ℝ) : 0 ≤ rootDuration b := l2_nonneg _ _
theorem errScale_pos (b M : ℝ) : 0 < errScale b M := by unfold errScale; positivity

section
omit [NormedSpace ℝ E]
theorem time_l2_est {a : ℝ} {q : ℝ → E} (hq : MemLp q 2 (timeVol b))
    (ha : 0 ≤ a) (h : ∀ᵐ t ∂timeVol b, ‖q t‖ ≤ a) :
    l2 (timeVol b) q ≤ a * rootDuration b := by
  refine l2_dominated hq.aestronglyMeasurable
    (memLp_time (continuous_const (y := (1 : ℝ))) b) ha ?_
  simpa using h
end

namespace EnergySystem

theorem error_at (h : EnergySystem hB b Y P F)
    (hy : Y (-b) = 0) (hp : P (-b) = 0) (hM : 0 ≤ M) (hr : MemLp R 2 𝕞)
    (hf : ∀ᵐ t ∂𝕞, ‖F t - R t‖ ≤ M * ‖T (Y t)‖) (ht : t ∈ J b) :
    ‖Y t‖ ≤ errScale b M * l2 𝕞 R ∧ ‖P t‖ ≤ errScale b M * l2 𝕞 R := by
  have hz : 1 ≤ Real.sqrt (1+M) := Real.one_le_sqrt.mpr (by linarith)
  have he := h.forced hM (Real.sq_sqrt (by positivity)) hz hr.norm
    (by
      filter_upwards [hf] with r hr'
      exact (norm_le_norm_sub_add (F r) (R r)).trans (add_le_add hr' le_rfl)) ht
  simp only [hy,hp,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,
    add_zero,mul_zero,zero_add,l2_norm hr,forcingBound] at he
  have he' : ‖Y t‖^2 + ‖P t‖^2 ≤ (errScale b M * l2 𝕞 R)^2 := by
    unfold errScale
    rw [show 18*Real.sqrt (1+M)*b = 9*Real.sqrt (1+M)*b+9*Real.sqrt (1+M)*b by ring,
      Real.exp_add] at he
    linarith only [he, sq_nonneg ‖Y t‖,sq_nonneg ‖P t‖]
  have hn := mul_nonneg (errScale_pos b M).le (l2_nonneg 𝕞 R)
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans he') hn,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans he') hn⟩

theorem error_source (h : EnergySystem hB b Y P F)
    (hy : Y (-b) = 0) (hp : P (-b) = 0) (hM : 0 ≤ M) (hr : MemLp R 2 𝕞)
    (hf : ∀ᵐ t ∂𝕞, ‖F t - R t‖ ≤ M * ‖T (Y t)‖) :
    l2 𝕞 F ≤ (M * errScale b M * rootDuration b + 1) * l2 𝕞 R := by
  have hl := l2_triangle (h.weak.source.sub hr) hr
  rw [sub_add_cancel] at hl
  have hn := mul_nonneg hM (mul_nonneg (errScale_pos b M).le (l2_nonneg 𝕞 R))
  have hu := time_l2_est (h.weak.source.sub hr) hn (by
    filter_upwards [hf,ae_restrict_mem measurableSet_Icc] with t ht ht'
    refine ht.trans (mul_le_mul_of_nonneg_left (le_trans ?_
      (h.error_at hy hp hM hr hf ht').1) hM)
    exact H₀.value_le _)
  linarith only [hl,hu]

theorem record_sub (h : EnergySystem hB b Y P F) (h' : EnergySystem hB b Y' P' F') :
    (h.sub h').record = h.record - h'.record := by
  refine Prod.ext rfl (Prod.ext rfl (Lp.ext ?_))
  exact (h.sub h').record_ae.trans
    ((h.record_ae.sub h'.record_ae).symm.trans (Lp.coeFn_sub _ _).symm)

theorem error_wall (h : EnergySystem hB b Y P F)
    (hy : Y (-b) = 0) (hp : P (-b) = 0) (hM : 0 ≤ M) (hr : MemLp R 2 𝕞)
    (hf : ∀ᵐ t ∂𝕞, ‖F t - R t‖ ≤ M * ‖T (Y t)‖) :
    ‖normalOp hB b n h.record‖ ≤
      ‖normalOp hB b n‖ * ((M * errScale b M * rootDuration b + 1) * l2 𝕞 R) := by
  have he : ‖h.record‖ = l2 𝕞 F := by
    rw [l2_eq_norm h.weak.source]
    simp [record,hy,hp,Prod.norm_def]
  exact ((normalOp hB b n).le_opNorm h.record).trans (mul_le_mul_of_nonneg_left
    (he.le.trans (h.error_source hy hp hM hr hf)) (norm_nonneg _))

end EnergySystem

end RobustWave
