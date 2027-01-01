module

public import Solution.LocalCarleman
public import Solution.ReachedMiddle
public import Solution.Trajectory

/-! Space-time integrals on arbitrary volumes, together with a continuous residual controlling the source. The index includes all component counts. -/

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

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

variable {hB : Admissible B} {M : ℝ} {en : Bool} {W₀ : Set (ℝ × X)}
  {f₀ : Traj hB n}

def volumeDensity (B : Body d X) (en : Bool) (w : ℝ × X → Vec n) (x : ℝ × X) :=
  ‖w x‖^2 + if en then ‖dt w x‖^2 + gradLength B w x^2 else 0

def excess (B : Body d X) (M : ℝ) (w : ℝ × X → Vec n) (x : ℝ × X) :=
  max 0 (‖waveOp B w x‖ - M*‖w x‖)

def mass (B : Body d X) (b : ℝ) (en : Bool) (w : ℝ × X → Vec n) (A : Set (ℝ × X)) :=
  ∫ x in A, volumeDensity B en w x ∂slab B.vol b

def defect (B : Body d X) (b M : ℝ) (w : ℝ × X → Vec n) :=
  ∫ x, excess B M w x^2 ∂slab B.vol b

def normalMass (B : Body d X) (b : ℝ) (G₀ : Set (ℝ × X)) (w : ℝ × X → Vec n) :=
  ∫ x in G₀, ‖traceD B w x‖^2 ∂slab B.area b

def cost (B : Body d X) (b : ℝ) (en : Bool) (W₀ G₀ : Set (ℝ × X)) (M : ℝ)
    (w : ℝ × X → Vec n) :=
  mass B b en w W₀ + normalMass B b G₀ w + defect B b M w

section
omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem bulk_le (B : Body d X) (en : Bool) (w : ℝ × X → Vec n) (x : ℝ × X) :
    ‖w x‖^2 ≤ volumeDensity B en w x := by
  unfold volumeDensity
  exact le_add_of_nonneg_right (by split <;> positivity)

theorem bulk_pos (B : Body d X) (en : Bool) (w : ℝ × X → Vec n) (x : ℝ × X) :
    0 ≤ volumeDensity B en w x := (sq_nonneg _).trans (bulk_le B en w x)

theorem mass_pos (B : Body d X) (b : ℝ) (en : Bool) (w : ℝ × X → Vec n) (U : Set (ℝ × X)) :
    0 ≤ mass B b en w U := integral_nonneg (bulk_pos B en w)

theorem error_pos (B : Body d X) (b M : ℝ) (w : ℝ × X → Vec n) :
    0 ≤ defect B b M w := integral_nonneg fun _ ↦ sq_nonneg _

theorem normalMass_pos (B : Body d X) (b : ℝ) (G₀ : Set (ℝ × X)) (w : ℝ × X → Vec n) :
    0 ≤ normalMass B b G₀ w := integral_nonneg fun _ ↦ sq_nonneg _

theorem cost_pos (B : Body d X) (b : ℝ) (en : Bool) (W₀ G₀ : Set (ℝ × X))
    (M : ℝ) (w : ℝ × X → Vec n) : 0 ≤ cost B b en W₀ G₀ M w :=
  add_nonneg (add_nonneg (mass_pos _ _ _ _ _) (normalMass_pos _ _ _ _)) (error_pos _ _ _ _)

theorem forcing_bound (B : Body d X) (M : ℝ) (w : ℝ × X → Vec n) (x : ℝ × X) :
    ‖waveOp B w x‖^2 ≤ 2*M^2*‖w x‖^2+2*excess B M w x^2 := by
  have h : ‖waveOp B w x‖ ≤ M*‖w x‖ + excess B M w x :=
    sub_le_iff_le_add'.mp (le_max_right _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by linarith only [sq_nonneg (M*‖w x‖ - excess B M w x)])
end

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem bulk_cont (hB : Admissible B) (en : Bool) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) :
    Continuous (volumeDensity B en w) := by
  unfold volumeDensity
  cases en
  · simpa using! hw.continuous.norm.pow 2
  exact (hw.continuous.norm.pow 2).add (((dt_reg hw).continuous.norm.pow 2).add
    ((hB.gradLength_continuous hw).pow 2))

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem excess_cont (hB : Admissible B) (M : ℝ) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) :
    Continuous (excess B M w) :=
  continuous_const.max ((hB.waveOp_reg hw).continuous.norm.sub (continuous_const.mul hw.continuous.norm))

def readings (hB : Admissible B) (b : ℝ) (en : Bool) (W₀ G₀ : Set (ℝ × X)) :
    Propagation.Readings (Σ n, Traj hB n) (ℝ × X) where
  mass i := Lorentz.mass B b en i.2.field
  obs M i := cost B b en W₀ G₀ M i.2.field
  pos _ _ := mass_pos _ _ _ _ _
  nonneg _ _ := cost_pos _ _ _ _ _ _ _
  mono i := fun U V h ↦ integral_mono_measure (Measure.restrict_mono h le_rfl)
    (.of_forall (bulk_pos _ _ _)) (hB.slab_int b (bulk_cont hB en i.2.reg)).integrableOn
  empty i := by simp [mass]
  union i U V := by
    have hi := hB.slab_int b (bulk_cont hB en i.2.reg)
    unfold mass
    rw [← integral_add_measure hi.integrableOn hi.integrableOn]
    exact integral_mono_measure (Measure.restrict_union_le _ _)
      (.of_forall (bulk_pos _ _ _)) (Integrable.add_measure hi.integrableOn hi.integrableOn)
end Lorentz

end RobustWave
