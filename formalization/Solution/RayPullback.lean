module

public import Solution.ScaledRay

/-! Pulling profiles along a single ray and recovering the principal transport derivative. -/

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


def origin (Y : Env d) : Env d := (Y.1,(Y.2.1.1,T.back Y.2.1),Y.2.2)
def stop (Y : Env d) : Env d × ℝ := (T.origin Y,T.span Y.2.1)
def visit (J : Env d × ℝ) : Env d :=
  (J.1.1,(J.1.2.1.1,T.flow (J.1.2.1,J.2)),J.1.2.2)

theorem stop_reg : Sm T.stop :=
  (contDiff_fst.prodMk ((contDiff_snd.fst.fst.prodMk (T.back_reg.comp contDiff_snd.fst)).prodMk
    contDiff_snd.snd)).prodMk (T.span_reg.comp contDiff_snd.fst)

theorem visit_reg : Sm T.visit :=
  contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.fst.prodMk (T.flow_reg.comp
    (contDiff_fst.snd.fst.prodMk contDiff_snd))).prodMk contDiff_fst.snd.snd)

variable {T}

theorem Good.recover (hg : T.Good ξ z u) (p : Knobs) (y₀ : Site d) :
    T.visit (T.stop (T.place p ξ y₀ z)) = T.place p ξ y₀ z := by
  change (p,(ξ,T.ray ξ z (T.span (ξ,z))),(T.place p ξ y₀ z).2.2) = _
  rw [hg.endpt]
  rfl

theorem Good.stops (hg : T.Good ξ z u) (p : Knobs) (y₀ : Site d) :
    ∀ᶠ t in 𝓝 (T.span (ξ,z)), T.stop (T.place p ξ y₀ (T.ray ξ z t)) =
      (T.origin (T.place p ξ y₀ z),t) := by
  filter_upwards [hg.inverse] with t ht
  simp only [place,stop,origin,ht.1,ht.2]

theorem Good.pull (hg : T.Good ξ z u) {G : Env d × ℝ → ℝ} (hG : Sm G)
    {j : ℝ} (h : HasDerivAt (fun t ↦ G (T.origin (T.place p ξ y₀ z),t)) j (T.span (ξ,z))) :
    T.op.form (T.phi ξ) (T.lift (G ∘ T.stop) p ξ y₀) z = j := by
  rw [hg.form]
  have hA := T.lift_reg (hG.comp T.stop_reg) p ξ y₀
  have ha := (hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hg.tangent
  rw [hg.endpt] at ha
  exact ha.unique (h.congr_of_eventuallyEq ((hg.stops p y₀).mono fun _ h ↦ congrArg G h))


end Tube

end Rays.Waves

end RobustWave
