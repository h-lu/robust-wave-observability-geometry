module

public import Solution.WKBField
public import Solution.ZeroGlue

/-! A compact pair of real carrier coordinates and the smooth vector field for normalized differentiation. -/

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


abbrev Circle (d : ℕ) := ℝ × Knobs × Env d
abbrev State (d : ℕ) := Circle d → ℝ

open Packet (word word_nil word_cons word_reg)
variable {η : ℝ} {J : Circle d} {F G : State d} {w : List (Site d)}

def angle (p : ℝ) : Knobs := (cos p,sin p)
def roll (p : Knobs) (ξ : Vec d) (y₀ : Site d) (l q η : ℝ) (z : Site d) : Circle d :=
  (η,angle (l*T.phi ξ z+q),T.place p ξ y₀ z)
def rateAt (Y : Env d) (u : Site d) := δ (0,u) T.phase Y.2.1
def speed (J : Circle d) (u : Site d) : Circle d :=
  (0,(-J.2.1.2 * T.rateAt J.2.2 u,J.2.1.1 * T.rateAt J.2.2 u),
    (J.1 * J.2.2.1.1) • T.step u J.2.2)
def spin (u : Site d) (F : State d) (J : Circle d) := δ (T.speed J u) F J

theorem rateAt_eq (Y : Env d) (u : Site d) :
    T.rateAt Y u = δ u (T.phi Y.2.1.1) Y.2.1.2 := by
  unfold phi
  rw [slice_deriv T.phase T.phase_reg]
  rfl

theorem roll_reg (p : Knobs) (ξ : Vec d) (y₀ : Site d) (l q η : ℝ) :
    Sm (T.roll p ξ y₀ l q η) := by
  have ha : Sm (fun z ↦ l * T.phi ξ z + q) :=
    (contDiff_const.mul (T.phi_reg ξ)).add contDiff_const
  exact contDiff_const.prodMk (((contDiff_cos.comp ha).prodMk (contDiff_sin.comp ha)).prodMk
    (T.place_reg p ξ y₀))

theorem speed_reg : Sm (fun x : Circle d × Site d ↦ T.speed x.1 x.2) := by
  have ha : Sm (fun x : Circle d × Site d ↦ T.rateAt x.1.2.2 x.2) :=
    ((T.phase_reg.fderiv_right (m:=∞) (by simp)).comp
      contDiff_fst.snd.snd.snd.fst).clm_apply (contDiff_const.prodMk contDiff_snd)
  have hb : Sm (fun x : Circle d × Site d ↦ T.step x.2 x.1.2.2) :=
    contDiff_const.prodMk ((contDiff_const.prodMk
      (contDiff_fst.snd.snd.fst.fst.smul contDiff_snd)).prodMk
      (((T.back_reg.fderiv_right (m := ∞) (by simp)).comp
        contDiff_fst.snd.snd.snd.fst).clm_apply (contDiff_const.prodMk contDiff_snd)))
  exact contDiff_const.prodMk
    (((contDiff_fst.snd.fst.snd.neg.mul ha).prodMk
      (contDiff_fst.snd.fst.fst.mul ha)).prodMk
        ((contDiff_fst.fst.mul contDiff_fst.snd.snd.fst.fst).smul hb))

theorem spin_reg (h : Sm F) (u : Site d) : Sm (T.spin u F) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply
    (T.speed_reg.comp (contDiff_id.prodMk contDiff_const))

theorem roll_bdd (p : Knobs) (ξ : Vec d) (y₀ : Site d) (l q η : ℝ) (z : Site d) :
    ‖(T.roll p ξ y₀ l q η z).2.1‖ ≤ 1 := by
  simp only [roll,angle,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨abs_cos_le_one _,abs_sin_le_one _⟩

end Tube

end Rays.Waves

end RobustWave
