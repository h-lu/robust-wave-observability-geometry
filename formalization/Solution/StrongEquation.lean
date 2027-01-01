module

public import Solution.TimeFTC

/-! A sufficient smooth vector criterion for the frozen solution and observation predicates. Apply it to construct test trajectories, without restricting the universal solution classes. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

structure StrongEquation (B : Body d X) (b : ℝ) (A : Potential X n)
    (w : ℝ × X → Vec n) : Prop where
  reg : ContMDiff (Iₛ d) (Iₑ n) ∞ w
  pot : Continuous A
  boundary : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0
  eqn : ∀ t ∈ J b, ∀ x ∈ interior B.D,
    dt (dt w) (t,x) = lap B (fun y ↦ w (t,y)) x - A (t,x) (w (t,x))

def bulk (B : Body d X) (A : Potential X n) (w : ℝ × X → Vec n) (φ : X → Vec n)
    (z : ℝ × X) : ℝ :=
  ⟪w z,lap B φ z.2⟫ - ⟪A z (w z),φ z.2⟫

def boundaryPair (h : ℝ × X → Vec n) (φ : X → Vec n) (z : ℝ × X) :=
  ⟪h z,φ z.2⟫

namespace StrongEquation

omit [IsManifold (Iₑ d) ∞ X] in
theorem test (hw : StrongEquation B b A w) (ht : t ∈ J b) : Test B (fun x ↦ w (t,x)) :=
  smooth_test_at hw.reg hw.boundary ht


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem bulk_integrable (hw : StrongEquation B b A w) (hB : Admissible B)
    (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ) : Integrable (bulk B A w φ) (slab B.vol b) := by
  apply hB.slab_int
  exact (hw.reg.continuous.inner (𝕜 := ℝ) ((hB.lap_smooth hφ).continuous.comp continuous_snd)).sub
    ((hw.pot.clm_apply hw.reg.continuous).inner (hφ.continuous.comp continuous_snd))

theorem boundary_integrable (hw : StrongEquation B b A w) (hB : Admissible B)
    (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ) :
    Integrable (boundaryPair (traceD B w) φ) (slab B.area b) := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  apply slab_integrable hB.wall_compact hB.area_ae
  exact (hB.traceD_continuous hw.reg b).inner (hφ.continuous.comp continuous_snd).continuousOn

theorem equation_pair (hw : StrongEquation B b A w) (hB : Admissible B) (ht : t ∈ J b)
    (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ) :
    pair B (dt (dt w)) t φ = (∫ x, bulk B A w φ (t,x) ∂B.vol) +
      ∫ x, boundaryPair (traceD B w) φ (t,x) ∂B.area := by
  let u := fun x ↦ w (t,x)
  let L := fun x ↦ A (t,x) (u x)
  have hu : ContMDiff (Iₑ d) (Iₑ n) ∞ u := space_reg hw.reg t
  have hL : Continuous L := (hw.pot.comp (continuous_const.prodMk continuous_id)).clm_apply hu.continuous
  have hh : Integrable (fun x ↦ ⟪L x,φ x⟫) B.vol :=
    hB.vol_int (hL.inner hφ.continuous).continuousOn
  have he : pair B (dt (dt w)) t φ = ∫ x, (⟪lap B u x,φ x⟫ - ⟪L x,φ x⟫) ∂B.vol := by
    apply integral_congr_ae
    filter_upwards [hB.volumeFacts.supported] with x hx
    simp only [hw.eqn t ht x hx,inner_sub_left,u,L]
  rw [he,integral_sub (hB.vol_int ((hB.lap_smooth hu).continuous.inner hφ.continuous).continuousOn) hh,
    (hw.test ht).green_normal hB hφ]
  unfold bulk
  rw [integral_sub (hB.vol_int (hu.continuous.inner (hB.lap_smooth hφ).continuous).continuousOn) hh]
  exact add_sub_right_comm _ _ _

theorem trace (hw : StrongEquation B b A w) (hB : Admissible B) :
    NormalTrace B b A w (dt w) (traceD B w) := by
  have := hB.volumeFacts.finite
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  refine ⟨hB.traceD_memLp hw.reg b,?_⟩
  intro φ hφ t ht
  have h₁ := hw.bulk_integrable hB hφ
  have h₂ := hw.boundary_integrable hB hφ
  rw [hB.pair_increment (dt_reg hw.reg) hφ.continuous ht]
  change _ = _ + (∫ z in Icc (-b) t ×ˢ univ, bulk B A w φ z ∂((volume : Measure ℝ).prod B.vol)) +
    ∫ z in Icc (-b) t ×ˢ univ, boundaryPair (traceD B w) φ z ∂((volume : Measure ℝ).prod B.area)
  rw [prefix_integral ht h₁,prefix_integral ht h₂,add_assoc,
    ← integral_add (prefix_int ht h₁).integral_prod_left (prefix_int ht h₂).integral_prod_left]
  apply congrArg (_ + ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hw.equation_pair hB ⟨hs.1,hs.2.trans ht.2⟩ hφ

theorem dynamics (hw : StrongEquation B b A w) (hB : Admissible B) :
    Dynamics B b A w (pair B (dt w)) := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  intro φ hφ t ht
  refine ⟨hB.pair_increment hw.reg hφ.1.continuous ht,?_⟩
  rw [(hw.trace hB).2 φ hφ.1 t ht]
  apply add_eq_left.mpr
  apply integral_eq_zero_of_ae
  have hs := slab_support b isClosed_frontier.measurableSet hB.area_ae
  filter_upwards [ae_mono (prefix_le_slab B.area ht) hs] with z hz
  simp [hφ.2 z.2 hz.2]

theorem energy (hw : StrongEquation B b A w) (hB : Admissible B) :
    Energy B b A w (dt w) (gradLength B w) :=
  ⟨hB.classical_H1 hw.reg hw.boundary,hB.cont_path (dt_reg hw.reg).continuous b,hw.dynamics hB⟩

theorem weak (hw : StrongEquation B b A w) (hB : Admissible B) :
    Weak B b A w (pair B (dt w)) := (hw.energy hB).weak hB.volumeFacts

end StrongEquation

end RobustWave
