module

public import Solution.InteriorMassive
public import Solution.CriticalObservability
public import Solution.Contraction
public import Solution.InvisibleObstruction

/-! Strictly interior support below the critical time and avoidance of every prescribed margin at equality. The negative bounds hold for the frozen weak-wave estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Endpoint
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {Ω K : Set (Vec d)} {b : ℝ} {n : ℕ}

variable (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
  (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b)
include hΩ hK hk hc hi hb

theorem inside (hlt : fullTime b < fullTime (radius K)) :
    ∃ A ⊆ interior K, IsCompact A ∧ ∀ k : ℕ,
      Massive (flat Ω) b ((flat Ω).D \ interior K) A k := by
  obtain ⟨C,hC,hcc,he,hv,hr⟩ := interior_large_radius hK hc hi hb
    (by unfold fullTime at hlt; linarith)
  obtain ⟨A,ha,hac,hw⟩ := Packet.interior_massive hΩ hcc he hv isOpen_interior hC
    (interior_subset.trans hk) hb hr.le
  exact ⟨A,ha,hac,hw ((flat Ω).D \ interior K) (disjoint_left.mpr fun _ hz hx ↦ hz.2 (ha hx)) _ Subset.rfl⟩

theorem margin_waves (hle : fullTime b ≤ fullTime (radius K))
    {W₀ : Set (Vec d)} (hw : Margin (flat Ω).D ((flat Ω).D \ K) W₀) (k : ℕ) :
    Massive (flat Ω) b (closure W₀) (flat Ω).D k := by
  have hr : b ≤ radius K := by unfold fullTime at hle; linarith
  have ho := hΩ.2.1.inter (isClosed_closure (s:=W₀)).isOpen_compl
  have hp : K ⊆ Ω ∩ (closure W₀)ᶜ := fun _ hx ↦ ⟨hk hx,fun hy ↦ (hw.2.2 hy).2 hx⟩
  obtain ⟨A,ha,_,he⟩ := Packet.interior_massive hΩ hK (hi.mono interior_subset)
    hc ho hp inter_subset_left hb hr
  exact he _ (disjoint_left.mpr fun _ hz hx ↦ (ha hx).2 hz) _ (fun _ hx ↦ subset_closure (ha hx).1) k

theorem necessary_radius (hn : 0 < n)
    (h : AllBalls (flat Ω) b (J b ×ˢ (Ω \ K)) n) : fullTime (radius K) ≤ fullTime b := by
  by_contra! hlt
  obtain ⟨_,_,_,ha⟩ := inside hΩ hK hk hc hi hb hlt
  exact (ha 0).no_allBalls hΩ.admissible hb hn
    (hΩ.2.1.measurableSet.diff hK.measurableSet) (fun _ hx ↦ subset_closure hx.1)
    (fun _ hx ↦ ⟨subset_closure hx.1,fun hy ↦ hx.2 (interior_subset hy)⟩) h

theorem margin_iff (hn : 0 < n) :
    WithMargin (flat Ω) b ((flat Ω).D \ K) n ↔ fullTime (radius K) < fullTime b := by
  constructor
  · rintro ⟨W₀,hw,ha⟩
    by_contra! hle
    exact (margin_waves hΩ hK hk hc hi hb hle hw 0).no_allBalls hΩ.admissible hb hn
      (hw.1.measurable isClosed_closure.measurableSet) hw.1.subset subset_closure ha
  · intro hr
    exact exterior_margin hΩ hK hk (hi.mono interior_subset) hc hb
      (by unfold fullTime at hr; linarith) hn

theorem limit_time (hl : diam K < fullTime (radius K)) (he : fullTime b = fullTime (radius K))
    (hn : 0 < n) : timeAll (flat Ω) (Ω \ K) n = ENNReal.ofReal (fullTime (radius K)) := by
  apply le_antisymm
  · exact (timeAll_le_of_allBalls hb
      (robust hΩ hK hk (hi.mono interior_subset) hb (hl.trans_eq he.symm) he.ge n)).trans_eq
        (congrArg ENNReal.ofReal he)
  · apply le_sInf
    rintro _ ⟨a,⟨ha,h⟩,rfl⟩
    exact ENNReal.ofReal_le_ofReal (necessary_radius hΩ hK hk hc hi ha hn h)

end Endpoint

end RobustWave
