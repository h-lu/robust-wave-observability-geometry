module

public import Solution.MassSum

/-! Integrated vector inequalities retain the exact squared norm of the vector source and the observed normal derivative. -/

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

def away (B : Body d X) (b s : ℝ) (θ : ℝ × X → ℝ) (w : ℝ × X → Vec n) (en : Bool) :=
  ∫ x, wt s θ x * (volumeDensity B en w x + ‖waveOp B w x‖^2) ∂slab B.vol b

def mainTerm (B : Body d X) (b s : ℝ) (φ : ℝ × X → ℝ)
    (χ : SmoothBumpFunction (Iₛ d) z) (w : ℝ × X → Vec n) (en : Bool) :=
  ∑ i, gain B b s φ (cut χ (compReal i w)) en

theorem away_int (hB : Admissible B) (hφ : Reg d φ) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (b s : ℝ) (en : Bool) :
    Integrable (fun x ↦ wt s φ x * (volumeDensity B en w x + ‖waveOp B w x‖^2)) (slab B.vol b) :=
  hB.slab_int _ ((wt_reg hφ s).continuous.mul
    ((bulk_cont hB en hw).add ((hB.waveOp_reg hw).continuous.norm.pow 2)))

theorem shell_eq (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (b s : ℝ) (en : Bool) :
    shell B b s φ a en =
      ∫ x, wt s φ x * (scalarDensity B en a x + box B a x ^2) ∂slab B.vol b := by
  have h1 := hB.slab_int b ((wt_reg hφ s).continuous.mul (scalar_cont hB en ha))
  have h2 := N_int hB b s hφ (box_reg hB ha)
  conv_rhs => arg 2; ext x; rw [mul_add]
  erw [integral_add h1 h2]
  unfold shell N D
  congr 1
  cases en
  · simp [scalarDensity]
  simp only [ite_true]
  rw [← integral_add (N_int hB b s hφ ha) (D_int hB b s hφ ha)]
  simp [scalarDensity,mul_add]

theorem shell_sum (hB : Admissible B) (hφ : Reg d φ)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (b s : ℝ) (en : Bool) :
    ∑ i, shell B b s φ (compReal i w) en = away B b s φ w en := by
  have ha := RellichField.component hw
  simp_rw [fun i ↦ shell_eq hB hφ (ha i) b s en]
  rw [← integral_finsetSum _ (fun i _ ↦ hB.slab_int b
    (f := fun x ↦ wt s φ x * (scalarDensity B en (compReal i w) x + box B (compReal i w) x ^ 2))
    ((wt_reg hφ s).continuous.mul ((scalar_cont hB en (ha i)).add
      ((box_reg hB (ha i)).continuous.pow 2))))]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,scalar_sum B en hw,wave_sq_sum B hw,away]

theorem main_focus (hB : Admissible B) (hφ : Reg d φ) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (b : ℝ) (hs : 0 ≤ s) (χ : SmoothBumpFunction (Iₛ d) z) (en : Bool) :
    s^3*focus B b s φ χ w ≤ mainTerm B b s φ χ w en := by
  rw [← focus_sum hB hφ hw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact le_add_of_nonneg_right (by split; exact mul_nonneg hs (D_nonneg _ _ _ _ _); exact le_rfl)

namespace EdgeWeight
variable (P : EdgeWeight C χ) (R : WallControl C G₀ χ)

theorem local_system (hB : Admissible B) (hb : -b ≤ b) (hg : MeasurableSet G₀)
    (hen : en = false → G₀ = ∅)
    {L : ℝ} (hL : ∀ x ∈ J b ×ˢ B.D, C.φ x ≤ L) :
    ∀ᶠ s in atTop, ∀ (n : ℕ) (w : ℝ × X → Vec n), ContMDiff (Iₛ d) (Iₑ n) ∞ w →
      (∀ t, ∀ x ∈ frontier B.D, w (t,x) = 0) →
      k C * mainTerm B b s C.φ χ w en ≤ 48*focus B b s C.φ χ (waveOp B w) +
        loss R*s^8*(away B b s P.θ w en + Real.exp (2*L*s)*normalMass B b G₀ w) := by
  filter_upwards [P.local_estimate R hB hb hg hen hL] with s h
  intro n w hw hz
  rw [mainTerm,← focus_wave hB C.pos.reg hw,← shell_sum hB P.reg hw,← wallMass_sum hB b G₀ hw]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ h _ (RellichField.component hw i)
    (fun t x hx ↦ by simp [compReal,hz _ _ hx])

end EdgeWeight
end Lorentz

end RobustWave
