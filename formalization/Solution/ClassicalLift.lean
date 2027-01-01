module

public import Solution.StrongEquation

/-! Lift genuine scalar slab waves into every positive component count by a fixed real direction. Time and space derivatives are unchanged by globalization. -/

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

def diagonal (n : ℕ) (V : ℝ × X → ℝ) : Potential X n :=
  fun z ↦ V z • ContinuousLinearMap.id ℝ (Vec n)

omit [TopologicalSpace X] [MeasurableSpace X] in
@[simp] theorem diagonal_apply (V : ℝ × X → ℝ) (z : ℝ × X) (v : Vec n) :
    diagonal n V z v = V z • v := rfl

omit [TopologicalSpace X] [MeasurableSpace X] in
theorem diagonal_one (V : ℝ × X → ℝ) : diagonal 1 V = scalar V := rfl

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem dt_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hw : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) :
    dt (L ∘ W) = L ∘ dt W := by
  funext z
  exact (L.hasFDerivAt.comp_hasDerivAt _ (time_hasDeriv hw z.1 z.2)).deriv

omit [IsManifold (Iₑ d) ∞ X] in
theorem StrongEquation.restrict_time (hw : StrongEquation B b A w) (hs : s ≤ b) :
    StrongEquation B s A w := by
  have hj : J s ⊆ J b := Icc_subset_Icc (neg_le_neg hs) hs
  exact ⟨hw.reg,hw.pot,fun _ ht ↦ hw.boundary _ (hj ht),fun _ ht ↦ hw.eqn _ (hj ht)⟩

theorem scalar_lift {f g : ℝ × X → ℝ} (e : Vec n)
    (hf : ContMDiff (Iₛ d) 𝓘(ℝ,ℝ) ∞ f) (hg : Continuous g)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, f (t,x) = 0)
    (he : ∀ t ∈ J b, ∀ x ∈ interior B.D,
      dt (dt f) (t,x) = lap B (fun y ↦ f (t,y)) x - g (t,x) * f (t,x)) :
    StrongEquation B b (diagonal n g) (fun z ↦ f z • e) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ e
  change StrongEquation B b (diagonal n g) (L ∘ f)
  refine ⟨L.contDiff.contMDiff.comp hf,hg.smul continuous_const,?_,?_⟩
  · intro t ht x hx
    simp only [Function.comp_apply,hz t ht x hx,map_zero]
  · intro t ht x hx
    rw [dt_map L hf,dt_map L (dt_reg hf),Function.comp_apply,he _ ht _ hx,map_sub,
      diagonal_apply,Function.comp_apply]
    rw [show lap B (fun y ↦ (L ∘ f) (t,y)) x = L (lap B (fun y ↦ f (t,y)) x) from
      lap_map B L (space_reg hf t x)]
    exact congrArg (_ - ·) (map_smul L _ _)


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

omit [BorelSpace X] in
theorem ClassicalWave.lift (hw : ClassicalWave B b V U) (hB : Admissible B) (e : Vec n) :
    ∃ A w, StrongEquation B b A w ∧
      (∀ z ∈ J b ×ˢ B.D, w =ᶠ[𝓝 z] fun y ↦ U y • e) ∧
      (∀ z ∈ J b ×ˢ B.D, A z = diagonal n V z) := by
  obtain ⟨f,hf,hf'⟩ := hw.2.1.globalize hB
  obtain ⟨g,hg,hg'⟩ := hw.1.globalize hB
  refine ⟨diagonal n g,fun z ↦ f z • e,scalar_lift e hf hg.continuous ?_ ?_,?_,?_⟩
  · intro t ht x hx
    rw [(hf' (t,x) ⟨ht,hB.frontier_sub hx⟩).eq_of_nhds,hw.2.2.1 t ht x hx]
  · intro t ht x hx
    have htx : (t,x) ∈ J b ×ˢ B.D := ⟨ht,interior_subset hx⟩
    have hu := hf' _ htx
    have he : (fun y ↦ f (t,y)) =ᶠ[𝓝 x] fun y ↦ U (t,y) :=
      hu.comp_tendsto (g := fun y ↦ (t,y)) (continuousAt_const.prodMk continuousAt_id).tendsto
    rw [(dt_germ (dt_germ hu)).eq_of_nhds,lap_germ B he,(hg' _ htx).eq_of_nhds,hu.eq_of_nhds]
    have h : dt (dt U) (t,x) - lap B (fun y ↦ U (t,y)) x + V (t,x) * U (t,x) = 0 :=
      hw.2.2.2 t ht x hx
    linarith
  · intro z hz
    filter_upwards [hf' z hz] with y hy
    exact congrArg (· • e) hy
  · intro z hz
    simp only [diagonal,(hg' _ hz).eq_of_nhds]

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.continuous_bound (hB : Admissible B) (hA : Continuous A) (b : ℝ) :
    ∃ M, 0 ≤ M ∧ InBall B b M A := by
  have := hB.volumeFacts.finite
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := -b) (b := b)).prod hB.2.1).exists_bound_of_continuousOn
    hA.continuousOn
  exact ⟨max C 0,le_max_right _ _,hA.aestronglyMeasurable,
    (slab_support b hB.2.1.isClosed.measurableSet hB.volumeFacts.ae_mem).mono
      fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩

end RobustWave
