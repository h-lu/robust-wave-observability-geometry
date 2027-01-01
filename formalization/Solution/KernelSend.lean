module

public import Solution.KernelExchange

/-! Normalized scalar transmutation acting on smooth Banach-valued paths and its exact residual decomposition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Transmute

open Aperture Real StarFront.Kernel
local notation "Sm" => ContDiff ℝ ∞
local notation "E" => Plane
local notation "θ" => ((1,0):E)
local notation "ξ" => ((0,axis 0):E)
variable {T M N t s a b : ℝ} {z : E} {f g : E → ℂ} {m k : ℕ} {v : Bool}
variable {ρ : Window}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {u w : ℝ → V}


def send (ρ : Window) (v : Bool) (T N : ℝ) (u : ℝ → V) (t : ℝ) :=
  gain ρ v T N • pour v (wave 0 0 T N) (crop ρ u) t

def spill (ρ : Window) (v : Bool) (T N : ℝ) (u : ℝ → V) (t : ℝ) :=
  gain ρ v T N • (pour v (residue T N) (crop ρ u) t + pour v (wave 0 0 T N) (fringe ρ u) t)

theorem map_send (H : V →L[ℝ] W) (ρ : Window) (v : Bool) (ht : 0 < T)
    (N : ℝ) (hu : Continuous u) (t : ℝ) :
    H (send ρ v T N u t) = send ρ v T N (H ∘ u) t := by
  have he : H ∘ crop ρ u = crop ρ (H ∘ u) := by
    ext1 s
    simp [crop]
  have hh : Continuous (crop ρ u) := ρ.continuous.smul hu
  rw [send,map_smul,map_pour H v (wave_reg _ _ ht _) hh (crop_support _ _),he,send]

omit [CompleteSpace V]
theorem send_smooth (ρ : Window) (v : Bool) (ht : 0 < T) (N : ℝ) (hu : Continuous u) :
    Sm (send ρ v T N u) :=
  contDiff_const.smul (action_smooth v (wave_reg _ _ ht _)
    (show Continuous (crop ρ u) from ρ.continuous.smul hu) (crop_support _ _))

theorem spill_smooth (ρ : Window) (v : Bool) (ht : 0 < T) (N : ℝ) (hu : Sm u) :
    Sm (spill ρ v T N u) :=
  contDiff_const.smul ((action_smooth v (residue_reg ht _) (crop_smooth _ hu).continuous
    (crop_support _ _)).add (action_smooth v (wave_reg _ _ ht _) (fringe_reg _ hu).continuous
    (fringe_support _ _)))

theorem spill_eq (ρ : Window) (v : Bool) (ht : 0 < T) (N : ℝ) (hu : Sm u) (t : ℝ) :
    Modes.boost (send ρ v T N u) t - send ρ v T N (Modes.boost u) t -
      N^2 • send ρ v T N u t = spill ρ v T N u t := by
  let f := wave 0 (0:Vec 1) T N
  have hf : Sm f := wave_reg _ _ ht _
  have hw := crop_smooth ρ hu
  have hc := crop_support ρ u
  have h := exchange ht v N hw hc t
  have hh := Modes.map_boost (gain ρ v T N • ContinuousLinearMap.id ℝ V)
    (action_smooth v hf hw.continuous hc) t
  have hz : HasCompactSupport (Modes.boost (crop ρ u)) := hc.deriv.deriv.neg
  change gain ρ v T N • Modes.boost (pour v f (crop ρ u)) t =
    Modes.boost (send ρ v T N u) t at hh
  rw [← hh,send,send,spill,fringe,pour_sub v hf (Modes.boost_smooth hw).continuous hz
    (crop_smooth _ (Modes.boost_smooth hu)).continuous (crop_support _ _),←h,
    smul_comm (N^2) (gain ρ v T N),←smul_sub,←smul_sub]
  congr 1
  unfold f
  abel

theorem send_deriv (ρ : Window) (v : Bool) (ht : 0 < T) (N : ℝ) (hu : Continuous u) (t : ℝ) :
    deriv (send ρ v T N u) t =
      gain ρ v T N • pour v (D θ (wave 0 0 T N)) (crop ρ u) t :=
  ((action_derivative v (wave_reg _ _ ht _) (show Continuous (crop ρ u) from ρ.continuous.smul hu)
    (crop_support ρ u) t).const_smul _).deriv

end Transmute

end RobustWave
