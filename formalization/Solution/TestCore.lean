module

public import Solution.StrongUnique
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! Build the Dirichlet pre-Hilbert space on precisely the audited smooth core. Off-domain values can differ at zero distance. Separation is performed by the uniform completion. -/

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

variable {φ ψ : X → Vec n}
theorem test_zero (B : Body d X) (n : ℕ) : Test B (0 : X → Vec n) :=
  ⟨contMDiff_const,fun _ _ ↦ rfl⟩

theorem Test.add (hφ : Test B φ) (hψ : Test B ψ) : Test B (φ+ψ) :=
  ⟨hφ.1.add hψ.1,fun x hx ↦ by rw [Pi.add_apply,hφ.2 x hx,hψ.2 x hx,zero_add]⟩

theorem Test.sub (hφ : Test B φ) (hψ : Test B ψ) : Test B (φ-ψ) := by
  simpa [sub_eq_add_neg] using hφ.add (hψ.smul (-1))

def testSub (B : Body d X) (n : ℕ) : Submodule ℝ (X → Vec n) where
  carrier := {φ | Test B φ}
  zero_mem' := test_zero B n
  add_mem' := fun h h' ↦ Test.add h h'
  smul_mem' := fun r _ h ↦ Test.smul h r

def Core (_hB : Admissible B) (n : ℕ) := ↥(testSub B n)

namespace Core
variable {hB : Admissible B}

instance : AddCommGroup (Core hB n) := inferInstanceAs <| AddCommGroup ↥(testSub B n)
instance : Module ℝ (Core hB n) := inferInstanceAs <| Module ℝ ↥(testSub B n)

def rep (u : Core hB n) : X → Vec n := (show ↥(testSub B n) from u).val
def ofTest (hB : Admissible B) {φ : X → Vec n} (hφ : Test B φ) : Core hB n :=
  (⟨φ,hφ⟩ : testSub B n)
theorem test (u : Core hB n) : Test B u.rep := (show ↥(testSub B n) from u).property
@[simp] theorem rep_ofTest (hB : Admissible B) (hφ : Test B φ) : (ofTest hB hφ).rep = φ := rfl
@[simp] theorem ofTest_rep (u : Core hB n) : ofTest hB u.test = u := rfl
@[simp] theorem rep_zero : (0 : Core hB n).rep = 0 := rfl
@[simp] theorem rep_add (u v : Core hB n) : (u+v).rep = u.rep + v.rep := rfl
@[simp] theorem rep_sub (u v : Core hB n) : (u-v).rep = u.rep - v.rep := rfl
@[simp] theorem rep_smul (r : ℝ) (u : Core hB n) : (r • u).rep = r • u.rep := rfl

variable [T2Space X] [BorelSpace X]

def valL (hB : Admissible B) (n : ℕ) : Core hB n →ₗ[ℝ] Lp (Vec n) 2 B.vol where
  toFun u := (u.test.memLp hB.volumeFacts).toLp u.rep
  map_add' u v := MemLp.toLp_add (u.test.memLp hB.volumeFacts) (v.test.memLp hB.volumeFacts)
  map_smul' r u := MemLp.toLp_const_smul r (u.test.memLp hB.volumeFacts)

theorem valL_ae (u : Core hB n) : valL hB n u =ᵐ[B.vol] u.rep :=
  (u.test.memLp hB.volumeFacts).coeFn_toLp

theorem valL_norm (u : Core hB n) : ‖valL hB n u‖ = l2 B.vol u.rep :=
  (l2_eq_norm (u.test.memLp hB.volumeFacts)).symm

variable [IsManifold (Iₑ d) ∞ X]

def lapL (u : Core hB n) : Lp (Vec n) 2 B.vol :=
  (u.test.memLp_lap hB).toLp (lap B u.rep)

theorem lapL_ae (u : Core hB n) : u.lapL =ᵐ[B.vol] lap B u.rep :=
  (u.test.memLp_lap hB).coeFn_toLp

def shifted (u : Core hB n) := valL hB n u - u.lapL

variable [SecondCountableTopology X]

theorem inner_lapL (u v : Core hB n) :
    ⟪valL hB n u,v.lapL⟫ = -(∫ x, gradPair B u.rep v.rep x ∂B.vol) := by
  rw [← u.test.green hB v.test.1,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.valL_ae,v.lapL_ae] with x hx hx'
  simp only [hx,hx']

theorem inner_shifted (u v : Core hB n) :
    ⟪valL hB n u,v.shifted⟫ = ⟪valL hB n u,valL hB n v⟫ +
      ∫ x, gradPair B u.rep v.rep x ∂B.vol := by
  rw [shifted,inner_sub_right,inner_lapL,sub_neg_eq_add]

theorem inner_self (u : Core hB n) : ⟪valL hB n u,u.shifted⟫ = h1 B u.rep ^ 2 := by
  rw [inner_shifted,real_inner_self_eq_norm_sq,valL_norm,h1,Real.sq_sqrt (by positivity),
    l2_sq (u.test.memLp_gradSize hB)]
  simp only [Real.norm_eq_abs,sq_abs,gradSize_sq B]

@[instance_reducible] def preInner (hB : Admissible B) (n : ℕ) : PreInnerProductSpace.Core ℝ (Core hB n) where
  inner u v := ⟪valL hB n u,v.shifted⟫
  conj_inner_symm u v := by
    simp only [starRingEnd_apply,star_trivial,inner_shifted]
    rw [real_inner_comm,gradPair_symm B v.rep u.rep]
  re_inner_nonneg u := by
    change 0 ≤ ⟪valL hB n u,u.shifted⟫
    rw [inner_self]
    exact sq_nonneg _
  add_left u v w := by rw [map_add,inner_add_left]
  smul_left u v r := by rw [map_smul,real_inner_smul_left]; rfl

instance : SeminormedAddCommGroup (Core hB n) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (Core hB n) _ _ _ (preInner hB n)
instance : InnerProductSpace ℝ (Core hB n) := InnerProductSpace.ofCore (preInner hB n)

theorem inner_def (u v : Core hB n) : ⟪u,v⟫ = ⟪valL hB n u,v.shifted⟫ := rfl

theorem norm_eq (u : Core hB n) : ‖u‖ = h1 B u.rep := by
  have hn := real_inner_self_eq_norm_sq u
  rw [inner_def,inner_self] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hn.symm

end Core

end RobustWave
