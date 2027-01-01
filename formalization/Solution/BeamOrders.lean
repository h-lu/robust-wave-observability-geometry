module

public import Solution.WordCriterion

/-! Finite order controls on compact coordinate sets, with no restriction on the transported center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric Lorentz.Repair
open Packet (word word_nil word_cons word_reg)
variable {d m n : ℕ} {u v z y : Site d} {T S : Tube d} {D : Beam d} {w : List (Site d)}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {ι : Type*} {R : Scale ι} {W : Weight R} {Z : Track d (Vec d) W}
  {A : ι → Beam d} {f g : ι → Site d → ℝ} {e : ℤ} {c : Bool}


namespace Beam

structure Cap (D : Beam d) (T : Tube d) (w : List (Site d)) (z : Site d) : Prop extends D.Valid where
  budget : T.Budget (T.order D.K) D.K
  len : w.length ≤ T.order D.K
  dir : ‖w.get‖ ≤ T.order D.K
  one : (1:ℝ) ≤ T.order D.K
  label : ‖D.ξ‖ ≤ T.order D.K
  point : ‖z‖ ≤ T.order D.K

namespace Cap
variable (h : D.Cap T w z)
include h

theorem bound (hh : ‖(T.place D.knobs D.ξ D.center z).2.2‖ ≤ 1) :
    ‖D.stamp T z‖ ≤ T.order D.K := by
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(h.small.trans (inv_le_one_of_one_le₀ h.high)).trans h.one,?_⟩
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(T.roll_bdd ..).trans h.one,?_⟩
  change ‖T.place D.knobs D.ξ D.center z‖ ≤ _
  rw [Prod.norm_def,max_le_iff,Prod.norm_def (x:=(T.place D.knobs D.ξ D.center z).2),max_le_iff]
  refine ⟨h.light.trans h.one,?_,hh.trans h.one⟩
  change ‖(D.ξ,z)‖ ≤ _
  rw [Prod.norm_def]; exact max_le h.label h.point

theorem words :
    |word w (D.wave T) z| ≤ |D.freq|^w.length * D.K ∧
    |word w (D.err T) z| ≤ |D.freq|^w.length * D.K := by
  by_cases hh : ‖(T.place D.knobs D.ξ D.center z).2.2‖ ≤ 1
  · exact h.budget.field h.param h.cancel h.len h.dir (z:=z) (ξ:=D.ξ)
      (y₀:=D.center) (q:=D.shift) (h.bound hh)
  · have he := outside (D:=D) (not_le.mp hh)
    rw [word_vanish he.1,word_vanish he.2,abs_zero]
    have hp := h.pos
    constructor <;> positivity

theorem leading (hh : ‖(T.place D.knobs D.ξ D.center z).2.2‖ ≤ 1/2) :
    |word w (D.wave T) z / D.freq^w.length -
      T.factor (T.stop (T.place D.knobs D.ξ D.center z)) *
        T.symbol w (T.place D.knobs D.ξ D.center z) *
        tone D.freq D.shift w.length (T.phi D.ξ) z| ≤ D.K * |D.ratio| := by
  have hh' := h.budget.leading h.param h.cancel h.len h.dir (z:=z) (ξ:=D.ξ)
    (y₀:=D.center) (q:=D.shift) (h.bound (hh.trans (by norm_num)))
  rw [T.amp_zero,T.solve_zero,Tube.cut_in hh,mul_one] at hh'
  exact hh'

end Cap
end Beam

end Rays.Waves

end RobustWave
