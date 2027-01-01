module

public import Solution.SelectedSize

/-! The algebraic correction on the positive-height set. Nonvanishing of the determinant is the last condition needed there. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront Module
namespace Batch
variable (Q : Batch P)

variable (Ω : Set (Vec d)) (u : Coeff P)

def bg (_ : Flat d) := Q.N^2
def detAt := jac (flat Ω) (Q.trial u) Q.H Q.bg
def fixedWave := field (flat Ω) (Q.trial u) Q.H Q.bg
def changeV := Lorentz.Repair.shift (flat Ω) (Q.trial u) Q.H Q.bg

structure Repaired : Prop where
  chosen : Q.Chosen Ω u
  regular : ∀ z, P.Active z → Q.detAt Ω u z ≠ 0

theorem trial_local (hz : 0 < P.h z) : Local (d:=d) (Q.trial u) z :=
  (Kernel.local_flat (Q.model_reg u z) _).congr (Q.trial_model u hz).symm

theorem H_local (hz : 0 < P.h z) : Local (d:=d) Q.H z :=
  (Kernel.local_flat Q.base_reg _).add
    ((Kernel.local_flat (sm_sum (A:=Q.localSet z) (fun S _ ↦ S.cover_reg Q)) _).congr
      (Q.pool_expansion hz).symm)

namespace Repaired
variable {Q Ω u} (h : Q.Repaired Ω u) (hΩ : SmoothDomain Ω) (hz : P.Active z)
include h hΩ hz

theorem equation :
    Local (d:=d) (Q.fixedWave Ω u) z ∧ Local (d:=d) (Q.changeV Ω u) z ∧
      Lorentz.box (flat Ω) (Q.fixedWave Ω u) z =
      (Q.N^2+Q.changeV Ω u z)*Q.fixedWave Ω u z :=
  exact_local hΩ.admissible (Q.trial_local u hz.2) (Q.H_local hz.2) (Local.const _)
    (Q.H_pos hz).ne' (h.chosen.size_pos hz).ne' (h.regular _ hz)

theorem nonzero : ¬ Q.fixedWave Ω u =ᶠ[𝓝 z] (0 : Flat d → ℝ) :=
  no_zero_field hΩ.admissible (Q.trial_local u hz.2) (Q.H_local hz.2) (Local.const _)
    (Q.H_pos hz).ne' (h.chosen.size_pos hz).ne' (h.regular _ hz)
end Repaired

end Batch

end Packet

end RobustWave
