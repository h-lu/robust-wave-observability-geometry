module

public import Solution.Corrected

/-! Application of the correction estimates to the selected wave on a varying band. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool} {J : ι → ℝ} {Ω : Set (Vec d)} {j : ι → ℕ} {u : ι → Coeff P}

open StarFront
namespace Sweep
variable (h : Sweep R Q (fun i ↦ (j i:ℝ)+1)) (hΩ : SmoothDomain Ω)
    (hx : ∀ᶠ i in R.l, P.band ((j i:ℝ)+1) (T.atPt i))
    (hu : ∀ᶠ i in R.l, (Q i).Chosen Ω (u i))
    (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include h hΩ hx hu hw

theorem data :
    Data (flat Ω) T (fun i ↦ (Q i).trial (u i)) (fun i ↦ (Q i).H) (fun i ↦ (Q i).bg) := by
  have ht := h.test (T:=T) (hx.mono fun _ hi ↦ band_in hi)
  have hc := hu.mono fun _ hi ↦ hi.cube_mem
  exact ⟨hΩ.admissible,ht.trial hw hc,ht.weight hw,hw,var_const T (ht.mass.pow 2),
    ht.trial_error hw hc hΩ,h.unit hΩ hu hx⟩

theorem det : ∀ᶠ i in R.l, (Q i).detAt Ω (u i) (T.atPt i) ≠ 0 :=
  (h.data hΩ hx hu hw).invert.1

theorem potential : Jets T 0 true (fun i ↦ (Q i).changeV Ω (u i)) :=
  (h.data hΩ hx hu hw).shift

theorem field : Jets T 1 false (fun i ↦ (Q i).fixedWave Ω (u i)) :=
  (h.data hΩ hx hu hw).change.restore (h.data hΩ hx hu hw).field

end Sweep

end Packet

end RobustWave
