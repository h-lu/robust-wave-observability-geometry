module

public import Solution.SlabEquation

/-! The corrected field is a genuine invisible classical wave, measured relative to any spatial set disjoint from the prescribed compact support. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {Ω : Set (Vec d)} {Q : Batch P} {u : Coeff P}
  {v : Ultrafilter (Flat d)} {z : Flat d}

open StarFront
namespace Batch.Repaired
variable (h : Q.Repaired Ω u) (hΩ : SmoothDomain Ω) (hD : P.D ⊆ Ω)
include h hΩ hD

theorem classical : ClassicalWave (flat Ω) (P.b+P.a/2) (Q.V Ω u) (Q.sol Ω u) := by
  have hh : J (P.b+P.a/2) ×ˢ closure Ω ⊆ strip P := fun z hz ↦ in_strip P z hz.1
  refine ⟨flat_smooth.mpr ⟨_,open_strip P,hh,h.pot_reg hΩ⟩,
    flat_smooth.mpr ⟨_,open_strip P,hh,h.wave_reg hΩ⟩,?_,?_⟩
  · intro t ht x hx
    exact Q.supports Ω u (in_strip P (t,x) ht)
      (fun he ↦ hx.2 (interior_maximal subset_closure hΩ.2.1 (hD he)))
  · intro t ht x _
    have he := h.strip_box hΩ (in_strip P (t,x) ht)
    change _ - _ = Q.V Ω u (t,x) * Q.sol Ω u (t,x) at he
    rw [←he]
    change dt (dt (Q.sol Ω u)) (t,x) - spaceLap (flat Ω) (Q.sol Ω u) (t,x) +
      (spaceLap (flat Ω) (Q.sol Ω u) (t,x) - dt (dt (Q.sol Ω u)) (t,x)) = 0
    ring

theorem invisible {Z : Set (Vec d)} (hZ : Disjoint Z P.D) :
    Invisible (flat Ω) (P.b+P.a/2) (J (P.b+P.a/2) ×ˢ Z) (Q.V Ω u) (Q.sol Ω u) := by
  refine ⟨h.classical hΩ hD,h.nontrivial hΩ hD,
    univ ×ˢ P.Dᶜ,isOpen_univ.prod P.compact.isClosed.isOpen_compl,?_,?_⟩
  · exact fun _ hz ↦ ⟨mem_univ _,disjoint_left.mp hZ hz.2⟩
  · exact fun z hz ↦ Q.supports Ω u (in_strip P _ hz.2.1) hz.1.2

omit h hΩ hD in
theorem localized {L : Set (Vec d)} (hl : P.D ⊆ L) :
    EqOn (Q.sol Ω u) 0 (J (P.b+P.a/2) ×ˢ ((flat Ω).D \ L)) :=
  fun _ hz ↦ Q.supports Ω u (in_strip P _ hz.1) (fun hh ↦ hz.2.2 (hl hh))

end Batch.Repaired

end Packet

end RobustWave
