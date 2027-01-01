module

public import Solution.PathLimits
public import Solution.SmoothReach

/-! Comparison of the continuous excess of a smooth approximation with errors against a merely measurable coefficient. -/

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

theorem defect_bound (h : WavePath hB b A w U Z F M) (hV : InBall B b M A)
    (hw : MemLp w 2 μ) (hM : 0 ≤ M) (f : Traj hB n) :
    defect B b M f.field ≤ 2 * l2 (timeVol b) (f.source-F)^2 +
      (2*M^2) * l2 μ (f.field-w)^2 := by
  have := hB.volumeFacts.finite
  let r := (fun z ↦ -waveOp B f.field z) - (fun z ↦ A z (w z))
  have hr : MemLp r 2 μ :=
    (hB.cont_path (hB.waveOp_reg f.reg).continuous.neg b).1.sub (hV.memLp_mul hw)
  have hd := (hB.cont_path f.reg.continuous b).1.sub hw
  have he : l2 (timeVol b) (f.source-F) = l2 μ r := by
    refine (section_norm hr ((memLp_time f.source_cont b).sub h.source).aestronglyMeasurable ?_).2
    filter_upwards [h.applied] with t ht
    exact ((f.source_ae t).symm.sub ht).trans (Lp.coeFn_sub _ _).symm
  rw [he,l2_sq hr,l2_sq hd,← integral_const_mul,← integral_const_mul,← integral_add
    (hr.norm.integrable_sq.const_mul _) (hd.norm.integrable_sq.const_mul _)]
  apply integral_mono_ae (hB.cont_path (excess_cont hB M f.reg) b).1.integrable_sq
    ((hr.norm.integrable_sq.const_mul _).add (hd.norm.integrable_sq.const_mul _))
  filter_upwards [hV.2] with z hz
  have hi : ‖waveOp B f.field z‖ ≤ ‖r z‖ + M*‖w z‖ := by
    refine le_trans ?_ (add_le_add (le_refl _) ((A z).le_of_opNorm_le hz (w z)))
    simpa [r] using norm_add_le (r z) (A z (w z))
  have hj : ‖w z‖ ≤ ‖(f.field-w) z‖ + ‖f.field z‖ := by
    simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
      (norm_sub_le ((f.field-w) z) (f.field z))
  have hl : excess B M f.field z ≤ ‖r z‖ + M*‖(f.field-w) z‖ := by
    exact max_le (by positivity) (by linarith only [hi,mul_le_mul_of_nonneg_left hj hM])
  refine (pow_le_pow_left₀ (le_max_left _ _) hl 2).trans ?_
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (‖r z‖-M*‖(f.field-w) z‖)]

theorem defect_limit (h : WavePath hB b A w U Z F M) (hV : InBall B b M A)
    (hw : MemLp w 2 μ) (hM : 0 ≤ M) {f : ℕ → Traj hB n}
    (hf : Tendsto (fun j ↦ l2 (timeVol b) ((f j).source-F)) atTop (𝓝 0))
    (hg : Tendsto (fun j ↦ l2 μ ((f j).field-w)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ defect B b M (f j).field) atTop (𝓝 0) := by
  have ht := ((hf.pow 2).const_mul 2).add ((hg.pow 2).const_mul (2*M^2))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j ↦ error_pos _ _ _ _) (fun j ↦ defect_bound h hV hw hM (f j))

end Lorentz

end RobustWave
