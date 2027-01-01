module

public import Solution.CriticalScale

/-! Reduction of failure on a fixed closed potential ball to a sequence of normalized energy data. The estimate to be contradicted still ranges over all weak solutions. -/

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

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

theorem uniform_runs (hB : Admissible B) (hb : 0 < b) (hM : 0 ≤ M)
    (hD : 0 < D) (h : ∀ R : Run hB b M n, R.size (-b) ≤ D * R.pay W) :
    OneBall B b W n M := by
  refine ⟨D,hD,fun V hV ↦ ?_⟩
  have h₀ : -b ∈ J b := ⟨le_rfl,neg_le_self hb.le⟩
  suffices e : InitialEstimate hB b W V D from e.all hV hM h₀.2 hD.le
  intro y p
  obtain ⟨Y,P,F,hf,rfl,rfl,ha⟩ := hV.energy_system hB h₀.2 hM y p
  let R : Run hB b M n := ⟨hb,hM,V,hV,Y,P,F,hf,ha⟩
  obtain ⟨v,hw,hr⟩ := R.realized
  exact ⟨_,_,hw,(hr _ h₀).1,(hr _ h₀).2.1,((hr _ h₀).2.2).trans_le (h R)⟩

theorem small_pay (hB : Admissible B) (hb : 0 < b) (hM : 0 ≤ M)
    (h : ¬ OneBall B b W n M) (hD : 0 < D) :
    ∃ R : Run hB b M n, R.size (-b) = 1 ∧ R.pay W ≤ 1/D := by
  obtain ⟨R,hR⟩ := not_forall.mp (fun hall ↦ h (uniform_runs hB hb hM hD (W := W) (n := n) hall))
  have hr := not_le.mp hR
  have hp := (mul_nonneg hD.le (R.pay_nn W)).trans_lt hr
  refine ⟨R.scale (R.size (-b))⁻¹,?_,(R.scale_pay_le _ _).trans ?_⟩
  · rw [Run.scale_size,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,div_le_div_iff₀ hp hD,one_mul,mul_comm]
  exact hr.le

theorem failure (hB : Admissible B) (hb : 0 < b) (hM : 0 ≤ M) (h : ¬ OneBall B b W n M) :
    ∃ R : ℕ → Run hB b M n, (∀ j, (R j).size (-b) = 1) ∧
      Tendsto (fun j ↦ (R j).pay W) atTop (𝓝 0) := by
  choose R hR hr using fun j : ℕ ↦ small_pay hB hb hM h (show 0 < (j:ℝ)+1 by positivity)
  exact ⟨R,hR,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun j ↦ (R j).pay_nn W) hr⟩

namespace Run
variable (R : Run hB b M n)

theorem size_to (hs : s ∈ J b) (ht : t ∈ J b) :
    R.size t ≤ shortFactor b M * R.size s := by
  obtain ⟨v,hw,h⟩ := R.realized
  have hp := R.hM
  let μ := Real.sqrt (1+M)
  have hh : μ^2 = 1+M := Real.sq_sqrt (by positivity)
  have hμ : 0 < μ := by unfold μ; positivity
  have h₁ := hw.growth hB R.ball hp hh hμ hs ht
  rw [(h _ ht).2.2,(h _ hs).2.2] at h₁
  have he : |t-s| ≤ 2*b := abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (by positivity))) hμ.le) (R.size_nn s))

theorem pos_le (t : ℝ) : ‖R.U t‖ ≤ R.size t :=
  le_of_sq_le_sq (by rw [size,stateSize,Real.sq_sqrt (by positivity)]; exact le_add_of_nonneg_right (sq_nonneg _))
    (R.size_nn _)

theorem vel_le (t : ℝ) : ‖R.Z t‖ ≤ R.size t :=
  le_of_sq_le_sq (by rw [size,stateSize,Real.sq_sqrt (by positivity)]; exact le_add_of_nonneg_left (sq_nonneg _))
    (R.size_nn _)

theorem unit_le (h : R.size (-b) = 1) (ht : t ∈ J b) : R.size t ≤ shortFactor b M := by
  simpa only [h,mul_one] using R.size_to R.start_time ht

theorem slab_le (h : R.size (-b) = 1) : l2 (slab B.vol b) R.w ≤ shortFactor b M * rootDuration b :=
  R.path.slab_bound hB.volumeFacts R.start_time.2 (shortFactor_nonneg _ _) (fun t ht ↦ by
    rw [l2_norm_of_rep (R.repr t ht)]
    exact (R.pos_le t).trans (R.unit_le h ht))

end Run

end Endpoint

end RobustWave
