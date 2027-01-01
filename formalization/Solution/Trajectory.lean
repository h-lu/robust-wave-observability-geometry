module

public import Solution.SmoothTrace
public import Solution.ForcedSystem
public import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Smooth time-dependent core functions, their Dirichlet time derivatives and the linear Cauchy data maps. -/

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

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

def timeCore (B : Body d X) (n : ℕ) : Submodule ℝ (ℝ × X → Vec n) where
  carrier := {f | ContMDiff (Iₛ d) (Iₑ n) ∞ f ∧ ∀ t, ∀ x ∈ frontier B.D, f (t,x) = 0}
  zero_mem' := ⟨contMDiff_const,fun _ _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1,fun t x hx ↦ by
    rw [Pi.add_apply,hf.2 t x hx,hg.2 t x hx,zero_add]⟩
  smul_mem' := fun r _ hf ↦ ⟨(r • ContinuousLinearMap.id ℝ (Vec n)).contDiff.contMDiff.comp hf.1,
    fun t x hx ↦ by rw [Pi.smul_apply,hf.2 t x hx,smul_zero]⟩

def Traj (_hB : Admissible B) (n : ℕ) := ↥(timeCore B n)

namespace Traj

instance : AddCommGroup (Traj hB n) := inferInstanceAs <| AddCommGroup ↥(timeCore B n)
instance : Module ℝ (Traj hB n) := inferInstanceAs <| Module ℝ ↥(timeCore B n)

variable (f g : Traj hB n)

def field (f : Traj hB n) : ℝ × X → Vec n := (show ↥(timeCore B n) from f).val

@[simp] theorem field_add : (f+g).field = f.field + g.field := rfl
@[simp] theorem field_sub : (f-g).field = f.field - g.field := rfl
@[simp] theorem field_smul (r : ℝ) : (r • f).field = r • f.field := rfl

theorem ext {f g : Traj hB n} (h : f.field = g.field) : f = g :=
  Subtype.ext (p := fun u ↦ u ∈ timeCore B n) h

def make (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t, ∀ x ∈ frontier B.D, w (t,x) = 0) : Traj hB n :=
  (⟨w,hw,hz⟩ : timeCore B n)

theorem reg : ContMDiff (Iₛ d) (Iₑ n) ∞ f.field := (show ↥(timeCore B n) from f).property.1
theorem wall (t : ℝ) : ∀ x ∈ frontier B.D, f.field (t,x) = 0 :=
  (show ↥(timeCore B n) from f).property.2 t

theorem test (t : ℝ) : Test B (fun x ↦ f.field (t,x)) := ⟨space_reg f.reg t,f.wall t⟩

theorem wall_dt (t : ℝ) (x : X) (hx : x ∈ frontier B.D) : dt f.field (t,x) = 0 := by
  have ht : (fun s ↦ f.field (s,x)) = fun _ ↦ (0 : Vec n) := funext fun s ↦ f.wall s x hx
  rw [dt,ht,deriv_const']

variable [IsManifold (Iₑ d) ∞ X]

def diff (hB : Admissible B) (n : ℕ) : Traj hB n →ₗ[ℝ] Traj hB n where
  toFun f := make hB (dt_reg f.reg) f.wall_dt
  map_add' f g := by
    apply Traj.ext
    funext z
    exact ((time_hasDeriv f.reg z.1 z.2).fun_add (time_hasDeriv g.reg z.1 z.2)).deriv
  map_smul' r f := by
    apply Traj.ext
    exact dt_map (r • ContinuousLinearMap.id ℝ (Vec n)) f.reg

@[simp] theorem field_diff : (diff hB n f).field = dt f.field := rfl

def atTime (hB : Admissible B) (n : ℕ) (t : ℝ) : Traj hB n →ₗ[ℝ] Core hB n where
  toFun f := ofTest hB (f.test t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsManifold (Iₑ d) ∞ X] in
@[simp] theorem rep_atTime (t : ℝ) : (atTime hB n t f).rep = fun x ↦ f.field (t,x) := rfl


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

def Y (f : Traj hB n) (t : ℝ) : H := embed hB n (atTime hB n t f)
def U (f : Traj hB n) (t : ℝ) : L := valL hB n (atTime hB n t f)
def P (f : Traj hB n) : ℝ → L := (diff hB n f).U
def acc (f : Traj hB n) : ℝ → L := (diff hB n f).P
def lapTime (f : Traj hB n) (t : ℝ) : L := (atTime hB n t f).lapL
def source (f : Traj hB n) (t : ℝ) := f.lapTime t - f.acc t

@[simp] theorem Y_val (t : ℝ) : T (f.Y t) = f.U t := H₀.value_embed _
omit [IsManifold (Iₑ d) ∞ X] [SecondCountableTopology X] in
theorem U_ae (t : ℝ) : f.U t =ᵐ[B.vol] fun x ↦ f.field (t,x) := (atTime hB n t f).valL_ae
omit [SecondCountableTopology X]
theorem P_ae (t : ℝ) : f.P t =ᵐ[B.vol] fun x ↦ dt f.field (t,x) := (diff hB n f).U_ae t
theorem acc_ae (t : ℝ) : f.acc t =ᵐ[B.vol] fun x ↦ dt (dt f.field) (t,x) := (diff hB n f).P_ae t
theorem lapTime_ae (t : ℝ) : f.lapTime t =ᵐ[B.vol] fun x ↦ spaceLap B f.field (t,x) :=
  (atTime hB n t f).lapL_ae

theorem source_ae (t : ℝ) : f.source t =ᵐ[B.vol] fun x ↦ -waveOp B f.field (t,x) := by
  filter_upwards [Lp.coeFn_sub (f.lapTime t) (f.acc t),f.lapTime_ae t,f.acc_ae t]
    with x hx hy hz
  rw [source,hx,Pi.sub_apply,hy,hz,waveOp,neg_sub]

end Traj

end RobustWave
