module

public import Solution.Separated

/-! One mode of arbitrarily prescribed data is approximable by actual Dirichlet trajectories. No smoothness of the eigenvector is presumed. -/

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


def attainable (hB : Admissible B) (b : ℝ) (n : ℕ) :=
  (LinearMap.range (data hB b n)).topologicalClosure

theorem attainable_closed (hB : Admissible B) (b : ℝ) (n : ℕ) :
    IsClosed (attainable hB b n : Set (CauchyData hB b n)) :=
  Submodule.isClosed_topologicalClosure _

theorem mode_profile (D : Modes hB n) (i : D.idx) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (b : ℝ) :
    profile b hc (D.U i) (D.b i) ((1-D.κ i) • D.b i) ∈ attainable hB b n := by
  obtain ⟨u,hu,hv,hl⟩ := D.tests i
  refine (attainable_closed hB b n).mem_of_tendsto (f := fun j ↦
    profile b hc (embed hB n (u j)) (valL hB n (u j)) (u j).lapL) (b := atTop) ?_ ?_
  · have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hc).2).2
    exact (tendsto_const_nhds.smul hu).prodMk_nhds ((tendsto_const_nhds.smul hv).prodMk_nhds
      ((((timeTensor b L (timeProfile b hc)).continuous.tendsto _).comp hl).sub
        (((timeTensor b L (timeProfile b hd)).continuous.tendsto _).comp hv)))
  filter_upwards with j
  exact Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr
    ⟨separate hc (u j),data_separate hc (u j) b⟩)

set_option maxHeartbeats 600000 in
theorem mode_data (D : Modes hB n) (i : D.idx) {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (b y p : ℝ) :
    (y • D.U i,p • D.b i,timeTensor b L (timeProfile b hq) (D.b i)) ∈ attainable hB b n := by
  obtain ⟨c,hc,hy,hp,hf⟩ := mode_ivp (-b) (D.ge_one i) hq y p
  suffices he : profile b hc (D.U i) (D.b i) ((1-D.κ i) • D.b i) =
      (y • D.U i,p • D.b i,timeTensor b L (timeProfile b hq) (D.b i)) by
    rw [← he]
    exact mode_profile D i hc b
  unfold profile
  rw [hy,hp]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply Lp.ext
  refine (Lp.coeFn_sub _ _).trans (EventuallyEq.trans ?_ (profile_ae hq _).symm)
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hc).2).2
  filter_upwards [profile_ae (b := b) hc ((1-D.κ i) • D.b i),profile_ae (b := b) hd (D.b i)]
    with t ht ht'
  rw [Pi.sub_apply,ht,ht',smul_smul,mul_comm (c t),← sub_smul,hf]

theorem mode_free (D : Modes hB n) (i : D.idx) (b y p : ℝ) :
    (y • D.U i,p • D.b i,(0 : TimeL2 b L)) ∈ attainable hB b n := by
  have hz : timeProfile b (contDiff_const (𝕜 := ℝ) (c := (0:ℝ))) = 0 := by
    apply Lp.ext
    exact ((memLp_time (continuous_const (y := (0:ℝ))) b).coeFn_toLp).trans (Lp.coeFn_zero ℝ 2 (timeVol b)).symm
  simpa only [hz,map_zero,zero_apply] using
    mode_data D i (contDiff_const (c := (0:ℝ))) b y p

end Traj

end RobustWave
