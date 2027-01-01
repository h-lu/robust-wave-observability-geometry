module

public import Solution.TransportPrimitive

/-! A family of local rays described by smooth data with geometric identities at the evaluation point. -/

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


abbrev Base (d : ℕ) := Vec d × Site d
abbrev Knobs := ℝ × ℝ
abbrev Env (d : ℕ) := Knobs × Base d × Site d
abbrev Profile (d : ℕ) := Env d → ℝ

structure Tube (d : ℕ) where
  op : Operator d
  phase : Base d → ℝ
  back : Base d → Site d
  span : Base d → ℝ
  flow : Base d × ℝ → Site d
  pot : Knobs × Site d → ℝ
  phase_reg : Sm phase
  back_reg : Sm back
  span_reg : Sm span
  flow_reg : Sm flow
  pot_reg : Sm pot

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}

def phi (ξ : Vec d) (z : Site d) := T.phase (ξ,z)

theorem phi_reg (ξ : Vec d) : Sm (T.phi ξ) :=
  T.phase_reg.comp (contDiff_const.prodMk contDiff_id)

def exitMap (ξ : Vec d) (z : Site d) := (ξ,T.back (ξ,z))
def ray (ξ : Vec d) (z : Site d) (t : ℝ) := T.flow (T.exitMap ξ z,t)

structure Good (ξ : Vec d) (z : Site d) (u : Site d) : Prop where
  eikonal : T.op.form (T.phi ξ) (T.phi ξ) z = 0
  form : ∀ a, T.op.form (T.phi ξ) a z = δ u a z
  endpt : T.ray ξ z (T.span (ξ,z)) = z
  tangent : HasDerivAt (T.ray ξ z) u (T.span (ξ,z))
  inverse : ∀ᶠ t in 𝓝 (T.span (ξ,z)),
    T.back (ξ,T.ray ξ z t) = T.back (ξ,z) ∧ T.span (ξ,T.ray ξ z t) = t

def place (p : Knobs) (ξ : Vec d) (y₀ z : Site d) : Env d :=
  (p,(ξ,z),p.1⁻¹ • (T.back (ξ,z) - y₀))
def lift (A : Profile d) (p : Knobs) (ξ : Vec d) (y₀ z : Site d) := A (T.place p ξ y₀ z)
def step (u : Site d) (Y : Env d) : Env d :=
  (0,(0,Y.1.1 • u),fderiv ℝ T.back Y.2.1 (0,u))
def D (u : Site d) (A : Profile d) (Y : Env d) := δ (T.step u Y) A Y

theorem place_reg (p : Knobs) (ξ : Vec d) (y₀ : Site d) : Sm (T.place p ξ y₀) :=
  contDiff_const.prodMk ((contDiff_const.prodMk contDiff_id).prodMk ((contDiff_const (c := p.1⁻¹)).smul
    ((T.back_reg.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const)))

theorem lift_reg (h : Sm A) (p : Knobs) (ξ : Vec d) (y₀ : Site d) :
    Sm (T.lift A p ξ y₀) := h.comp (T.place_reg p ξ y₀)

theorem step_reg (u : Site d) : Sm (T.step u) :=
  contDiff_const.prodMk ((contDiff_const.prodMk
    ((contDiff_fst.fst).smul contDiff_const)).prodMk
    (((T.back_reg.fderiv_right (m := ∞) (by simp)).comp contDiff_snd.fst).clm_apply contDiff_const))

theorem D_reg (h : Sm A) (u : Site d) : Sm (T.D u A) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (T.step_reg u)

end Tube

end Rays.Waves

end RobustWave
