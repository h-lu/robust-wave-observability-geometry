module

public import Solution.ImpulsePath
public import Solution.ModeTests

/-! An integrated Hilbert formulation derived from the frozen tests. Density of the actual image under 1 − Δ identifies the displacement primitive in the Dirichlet space. -/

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

def past (b : ℝ) (f : ℝ → E) (t : ℝ) := ∫ s in Icc (-b) t, f s

theorem past_inner {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {f : ℝ → G}
    (ht : t ∈ J b) (hf : ContinuousOn f (J b)) (c : G) :
    (∫ r in Icc (-b) t, ⟪f r,c⟫) = ⟪past b f t,c⟫ :=
  integral_inner_left ((show Integrable f 𝕞 from hf.integrableOn_compact isCompact_Icc).mono_measure (prefix_measure_le ht)) c

structure WeakSystem (hB : Admissible B) (b : ℝ) (U : ℝ → Lp (Vec n) 2 B.vol)
    (Z : ℝ → H₀ hB n) (F : ℝ → Lp (Vec n) 2 B.vol) : Prop where
  pos : ContinuousOn U (J b)
  vel : ContinuousOn Z (J b)
  source : MemLp F 2 (Measure.restrict (volume : Measure ℝ) (J b))
  first : ∀ t ∈ J b, (H₀.value hB n).adjoint (U t - U (-b)) = past b Z t
  second : ∀ t ∈ J b, past b U t =
    H₀.value hB n ((H₀.value hB n).adjoint (past b U t - past b F t) - (Z t - Z (-b)))

theorem Dynamics.first_path (h : Dynamics B b A w v)
    (hu : ∀ r ∈ J b, (fun x ↦ w (r,x)) =ᵐ[B.vol] U r)
    (hZ : ContinuousOn Z (J b))
    (hz : ∀ r ∈ J b, ∀ g : Core hB n, ⟪Z r,embed hB n g⟫ = v r g.rep)
    (ht : t ∈ J b) : (T).adjoint (U t - U (-b)) = past b Z t := by
  apply DualData.riesz_ext
  intro g
  have h₀ : -b ∈ J b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := (h _ g.test t ht).1
  have hi : (∫ r in Icc (-b) t, v r g.rep) = ⟪past b Z t,embed hB n g⟫ := by
    rw [← past_inner ht hZ]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (hz r ⟨hr.1,hr.2.trans ht.2⟩ g).symm
  rw [pair,pair,pair_L2 (hu t ht) g.valL_ae.symm,pair_L2 (hu _ h₀) g.valL_ae.symm,hi] at he
  rw [ContinuousLinearMap.adjoint_inner_left,H₀.value_embed,inner_sub_left,he,add_sub_cancel_left]

theorem Dynamics.second_path (h : Dynamics B b A w v) (hV : InBall B b M A)
    (hw : MemLp w 2 (slab B.vol b)) (hU : ContinuousOn U (J b))
    (hu : ∀ r ∈ J b, (fun x ↦ w (r,x)) =ᵐ[B.vol] U r)
    (hz : ∀ r ∈ J b, ∀ g : Core hB n, ⟪Z r,embed hB n g⟫ = v r g.rep)
    (hF : MemLp F 2 𝕞)
    (hf : ∀ᵐ r ∂𝕞, (fun x ↦ A (r,x) (w (r,x))) =ᵐ[B.vol] F r)
    (ht : t ∈ J b) :
    past b U t = T ((T).adjoint (past b U t - past b F t) - (Z t - Z (-b))) := by
  refine ext_inner_right ℝ fun y ↦ ?_
  refine (dense_shift hB n).induction_on (p := fun y ↦ ⟪past b U t,y⟫ =
    ⟪T ((T).adjoint (past b U t - past b F t) - (Z t - Z (-b))),y⟫)
    y (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    fun g ↦ ?_
  have h₀ : -b ∈ J b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he := (h _ g.test t ht).2
  rw [impulse_L2 hB ht hV hw hU hu hF hf g.test.1 g.valL_ae g.lapL_ae] at he
  change ⟪past b U t,g.shifted⟫ = ⟪_,g.shifted⟫
  rw [← H₀.inner_embed,inner_sub_left,inner_sub_left,hz t ht,hz _ h₀,he,
    ContinuousLinearMap.adjoint_inner_left,H₀.value_embed,inner_sub_left,
    shifted,inner_sub_right]
  unfold past
  abel

end RobustWave
