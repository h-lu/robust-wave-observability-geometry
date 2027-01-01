module

public import Solution.GeneratorLower

/-! On the set where the envelope controls the comparison weight, the true four-generator size stays polynomially invertible under rapidly decaying side contributions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Lorentz.Repair Aperture
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R}
  {P : Track d (Vec d) W} {e j : ℤ} {c c' : Bool} {m : ℕ}
  {f g : ι → ℝ × Vec d → ℝ} {F G : ι → ℝ × Vec d → ℂ}
local notation "Sm" => ContDiff ℝ ∞

namespace Kernel
open Real
variable {p : Vec d} {T N : ι → ℝ} {M : ℝ}

namespace Setup
variable (h : Setup p P M T N)
include h

theorem pair (hd : 1 ≤ d) (Ω : Set (Vec d))
    (hu : Poly R (fun i ↦ W.val i / envelope p (T i) (N i) (P.atPt i))) :
    UnitAt W 0 (pairSize (flat Ω) W P.atPt (fun i ↦ core p (T i) (N i))) := by
  apply UnitAt.lower W ((Poly.const R 16).mul ((hu.mul (h.lead_bulk hd)).pow 2))
  filter_upwards [h.patch,W.pos] with i hi hw
  have hl := hi.lead_pos hd
  have he : 0 < envelope p (T i) (N i) (P.atPt i) := exp_pos _
  have hh := hi.strength hd Ω
  simp only [Pi.mul_apply,Pi.pow_apply,pairSize,abs_div,abs_of_pos (sq_pos_of_pos hw)]
  field_simp
  linarith only [hh]

theorem stable (hd : 1 ≤ d) {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω)
    (hv : Grade W 1 false (fun i ↦ envelope p (T i) (N i) (P.atPt i)))
    (hu : Poly R (fun i ↦ W.val i / envelope p (T i) (N i) (P.atPt i)))
    (hw : P.get g =ᶠ[R.l] W.val)
    (hf : Jets P 1 true (f - fun i ↦ core p (T i) (N i))) :
    UnitAt W 0 (P.get fun i ↦ size (flat Ω) (f i) (g i)) := by
  have hc := h.core_bounds hv
  exact size_lower (hf.restore hc) hw (stable_pair hc hf hΩ.admissible (h.pair hd Ω hu))

end Setup

end Kernel

end StarFront

end RobustWave
