module

public import Solution.TuneVariation
public import Solution.FrameLorentz
public import Solution.SpaceProduct

/-! Calibration at an orthonormal frame identifies the normal time coefficient of the full sensor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
variable (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p


open Select Ortho
variable [T2Space X]
omit [T2Space X] in
theorem chart_square {a : X → ℝ} (ha : Nice a) (hy : MatchesAt B p P y)
    (hz : view p a y = 0) :
    P.op (view p a * view p a) y =
      -2 * (fderiv ℝ (view p a) y) (sharp B p y (fderiv ℝ (view p a) y)) := by
  have hh := hy.2 (a*a) (ha.mul ha)
  change P.op (view p a * view p a) y =
    a ((cₚ).symm y) * a ((cₚ).symm y) - lap B (a*a) ((cₚ).symm y) at hh
  change a ((cₚ).symm y) = 0 at hz
  rw [hh,lap_mul B ha ha,hz,gradDot_chart B ((cₚ).map_target hy.1) (ha _) (ha _),
    (cₚ).right_inv hy.1,chartGrad]
  unfold view
  ring

theorem principal_square (hy : MatchesAt B p P y) (hf : Sm f) (hz : f y = 0) :
    P.op (f*f) y = -2 * (fderiv ℝ f y) (sharp B p y (fderiv ℝ f y)) := by
  obtain ⟨a,ha,_,he⟩ := localize hy.1 univ_mem hf
  rw [←(P.op_germ (he.mul he)).eq_of_nhds,chart_square ha hy (he.eq_of_nhds.trans hz),
    he.fderiv_eq]

def calibrated (x : V) (w : Flat (d+1)) (c s : ℝ) : Tune (d+1) :=
  ⟨gForm B A.p x (A.U.F x w.2),w.1,c,s⟩

variable {A}
theorem Point.top (hy : A.Point x) (w : Flat (d+1)) (c s : ℝ) :
    -A.P.op ((A.calibrated x w c s).test 0 x).f x = -(c*‖w.2‖^2) := by
  let U := A.calibrated x w c s
  have he : fderiv ℝ (U.phase x) x = U.cov := by
    ext1 v
    exact congrFun (U.grad x v) x
  change -A.P.op (U.test 0 x).f x = _
  rw [U.base_zero,A.P.op_smul (times (U.reg x) (U.reg x)),Pi.smul_apply,
    principal_square hy.acts (U.reg x) (U.vanish x),he,smul_eq_mul,
    ←hy.aligned.dot hy.profile.target,real_inner_self_eq_norm_sq]
  have ht : ‖read (A.U.F x) U.cov‖^2 = ‖w.2‖^2 :=
    (hy.aligned.norm _).trans ((hy.aligned w.2 w.2).trans (real_inner_self_eq_norm_sq _))
  rw [ht]
  change -(-(c/2)*_) = _
  ring

end Recovery.Compass

end RobustWave
