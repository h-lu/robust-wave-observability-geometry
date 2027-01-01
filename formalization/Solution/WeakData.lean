module

public import Solution.PotentialEvolution
public import Solution.WaveGrowth
public import Solution.PathBound
public import Solution.TimeRestriction

/-! Continuous dependence in the weak norm for the same time-dependent multiplier, including data not in the energy space. -/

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
variable {a C : ℝ} {O : Set X} {W : Set (ℝ × X)} {v' : ℝ → (X → Vec n) → ℝ}
    {G : ℝ → Lp (Vec n) 2 B.vol} {r : ℝ × X → Vec n}

theorem WavePath.sub (h : WavePath hB b A w U Z F M) (g : WavePath hB b A q P Y G M)
    (hv : InBall B b M A) (hM : 0 ≤ M) :
    WavePath hB b A (w-q) (U-P) (Z-Y) (F-G) M := by
  refine ⟨h.toWeakSystem.sub g.toWeakSystem,fun t ht ↦ ?_,?_,
    (h.acts.sub g.acts).bound hv hB.volumeFacts.finite hM⟩
  · exact ((h.repr t ht).sub (g.repr t ht)).trans (Lp.coeFn_sub _ _).symm
  filter_upwards [h.applied,g.applied] with t ht ht'
  filter_upwards [ht,ht',Lp.coeFn_sub (F t) (G t)] with x hx hx' he
  simp only [Pi.sub_apply,he,map_sub,hx,hx']

def stateSize (u : L) (z : H) := Real.sqrt (‖u‖ ^ 2 + ‖z‖ ^ 2)

def shortFactor (b M : ℝ) :=
  Real.sqrt (1+M)*Real.exp (5*Real.sqrt (1+M)*(2*b))

theorem shortFactor_nonneg (b M : ℝ) : 0 ≤ shortFactor b M :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem WavePath.initial (h : WavePath hB b A w U Z F M) (hM : 0 ≤ M)
    (ht : t ∈ J b) :
    ‖U t‖ ≤ shortFactor b M * stateSize (U (-b)) (Z (-b)) := by
  let μ := Real.sqrt (1+M)
  have hμ : μ^2 = 1+M := Real.sq_sqrt (by positivity)
  have hp : 0 < μ := by unfold μ; positivity
  have hl : -b ∈ J b := ⟨le_rfl,ht.1.trans ht.2⟩
  obtain ⟨D⟩ := modes_nonempty hB n
  have h₁ := (D.weakPower_bound hM (U t) (Z t)).1.1
  have h₂ := (D.weakPower_bound hM (U (-b)) (Z (-b))).1.2
  have hs : |t - -b| ≤ 2*b := abs_le.mpr ⟨by linarith [ht.1,ht.2],by linarith [ht.2]⟩
  unfold stateSize shortFactor
  apply le_trans (b := μ * Real.exp (5*μ*|t - -b|) *
    Real.sqrt (‖U (-b)‖^2 + ‖Z (-b)‖^2))
  · apply power_to_growth (Real.sqrt_nonneg _) hp (by positivity) ?_ ?_
      (h.weak_growth D hM hμ hp hl ht)
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h₁
    rwa [hμ,Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by positivity))) hp.le)
    (Real.sqrt_nonneg _)

theorem WavePath.obs_dist (h : WavePath hB b A w U Z F M) (g : WavePath hB b A q P Y G M)
    (hw : PathL2 B.vol b w) (hq : PathL2 B.vol b q) (hv : InBall B b M A)
    (hM : 0 ≤ M) (hb : -b ≤ b) (W : Set (ℝ × X)) :
    l2 ((slab B.vol b).restrict W) w ≤ shortFactor b M *
      stateSize (U (-b)-P (-b)) (Z (-b)-Y (-b)) * rootDuration b +
      l2 ((slab B.vol b).restrict W) q := by
  refine hw.region_bound hq hB.volumeFacts hb
    (mul_nonneg (shortFactor_nonneg _ _) (Real.sqrt_nonneg _)) h.repr g.repr (fun t ht ↦ ?_)
  rw [dist_eq_norm]
  exact (h.sub g hv hM).initial hM ht

end RobustWave
