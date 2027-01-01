module

public import Solution.FreeThreshold

/-! Energy trajectories with a measured potential bound. Their dual velocity and displacement are identified with the frozen weak representatives. -/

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

variable {hB : Admissible B} {b s t M : ℝ} 
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

structure Run (hB : Admissible B) (b M : ℝ) (n : ℕ) where
  hb : 0 < b
  hM : 0 ≤ M
  V : Potential X n
  ball : InBall B b M V
  Y : ℝ → H₀ hB n
  P : ℝ → Lp (Vec n) 2 B.vol
  F : ℝ → Lp (Vec n) 2 B.vol
  sys : EnergySystem hB b Y P F
  act : Acts B b V (H₀.value hB n ∘ Y) F

namespace Run

variable (R : Run hB b M n)

def U := T ∘ R.Y
def Z := (T).adjoint ∘ R.P
def size (t : ℝ) := stateSize (R.U t) (R.Z t)
def w := (R.sys.energy R.hb R.ball R.act).choose
def pay (W : Set (ℝ × X)) := l2 ((slab B.vol b).restrict W) R.w

include R in
theorem start_time : -b ∈ J b := ⟨le_rfl,neg_le_self R.hb.le⟩

theorem realized :
    ∃ v, Weak B b R.V R.w v ∧ ∀ t ∈ J b,
      (fun x ↦ R.w (t,x)) =ᵐ[B.vol] R.U t ∧
      (∀ f : Core hB n, v t f.rep = ⟪R.P t,valL hB n f⟫) ∧
      xNorm B R.w v t = R.size t := by
  obtain ⟨p,g,he,_,hr⟩ := (R.sys.energy R.hb R.ball R.act).choose_spec
  have hw : Weak B b R.V R.w (pair B p) := he.weak hB.volumeFacts
  obtain ⟨U',Z',_,h,ht⟩ := hw.hilbert hB R.ball R.hM
  refine ⟨_,hw,fun t ht' ↦ ?_⟩
  have hu : R.U t = U' t := Lp.ext ((hr _ ht').1.symm.trans (h.repr t ht'))
  have hp (f : Core hB n) : pair B p t f.rep = ⟪R.P t,valL hB n f⟫ :=
    pair_L2 (hr _ ht').2.1 f.valL_ae.symm
  have hz : R.Z t = Z' t := by
    apply DualData.riesz_ext
    intro f
    rw [(ht t ht').1,hp,Z,Function.comp_apply,ContinuousLinearMap.adjoint_inner_left,H₀.value_embed]
  exact ⟨(hr _ ht').1,hp,by rw [(ht t ht').2,size,hu,hz]; rfl⟩

theorem path : PathL2 B.vol b R.w := R.realized.choose_spec.1.1

theorem repr (t : ℝ) (ht : t ∈ J b) :
    (fun x ↦ R.w (t,x)) =ᵐ[B.vol] R.U t := (R.realized.choose_spec.2 t ht).1

theorem bound : ∀ᵐ r ∂timeVol b, ‖R.F r‖ ≤ M * ‖R.U r‖ :=
  R.act.bound R.ball hB.volumeFacts.finite R.hM

theorem wave : WavePath hB b R.V R.w R.U R.Z R.F M := by
  refine ⟨R.sys.weak,R.repr,?_,R.bound⟩
  filter_upwards [R.act,ae_restrict_mem measurableSet_Icc] with t ht ht'
  exact EventuallyEq.trans ((R.repr t ht').mono fun x hx ↦ by
    change R.V (t,x) (R.w (t,x)) = R.V (t,x) (T (R.Y t) x)
    exact congrArg (R.V (t,x)) hx) ht

theorem pay_nn (W : Set (ℝ × X)) : 0 ≤ R.pay W := l2_nonneg _ _
theorem size_nn (t : ℝ) : 0 ≤ R.size t := Real.sqrt_nonneg _

end Run

end Endpoint

end RobustWave
