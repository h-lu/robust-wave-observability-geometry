module

public import Solution.CarrierSums

/-! At zero inverse frequency every rescaled directional derivative has the full product symbol. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}
open Packet (word word_nil word_cons word_reg)
variable {η : ℝ} {J : Circle d} {F G : State d} {w : List (Site d)}


theorem angle_deriv (Y : Env d) (q : ℝ) :
    HasDerivAt (fun t ↦ ((0:ℝ),angle t,Y)) (0,(-sin q,cos q),0) q :=
  (hasDerivAt_const ..).prodMk (((hasDerivAt_cos q).prodMk (hasDerivAt_sin q)).prodMk
    (hasDerivAt_const ..))

theorem spin_zero (hF : Sm F) (u : Site d) (Y : Env d) (q r : ℝ)
    (h : HasDerivAt (fun t ↦ F (0,angle t,Y)) r q) :
    T.spin u F (0,angle q,Y) = T.rateAt Y u * r := by
  have hh := (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q
    (angle_deriv Y q)
  have hd := hh.unique h
  have he : T.speed (0,angle q,Y) u = T.rateAt Y u • ((0:ℝ),(-sin q,cos q),(0 : Env d)) := by
    simp [speed,angle,mul_comm]
  rw [spin,δ,he,map_smul]
  exact congrArg (T.rateAt Y u * ·) hd

def symbol (w : List (Site d)) (Y : Env d) := (w.map (T.rateAt Y)).prod

theorem turns_zero (m : ℕ) (Y : Env d) (w : List (Site d)) (q : ℝ) :
    T.turns w (T.whole m) (0,angle q,Y) =
      T.amp 0 Y * T.symbol w Y * cos (q + w.length * (Real.pi/2)) := by
  induction w generalizing q with
  | nil =>
    change T.whole m (0,angle q,Y) = _
    simp [T.whole_zero,symbol]
  | cons v w ih =>
    change T.spin v (T.turns w (T.whole m)) _ = _
    have ha : HasDerivAt (fun t ↦ T.turns w (T.whole m) (0,angle t,Y))
        (T.amp 0 Y * T.symbol w Y * -sin (q + w.length * (Real.pi/2))) q := by
      simp_rw [ih]
      simpa only [mul_one] using (((hasDerivAt_id' q).add_const
        (w.length * (Real.pi/2))).cos.const_mul (T.amp 0 Y * T.symbol w Y))
    rw [T.spin_zero (T.turns_reg (T.whole_reg m) w) _ _ _ _ ha,
      List.length_cons,Nat.cast_succ,add_mul,one_mul,←add_assoc,cos_add_pi_div_two]
    simp only [symbol,List.map_cons,List.prod_cons]
    ring

end Tube

end Rays.Waves

end RobustWave
