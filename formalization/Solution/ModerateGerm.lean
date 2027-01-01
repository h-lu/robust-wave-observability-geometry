module

public import Solution.LocalSectionRates
public import Solution.QuotientBounds

/-! Polynomial germs represented simultaneously on one neighborhood by global smooth families. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Lorentz.Repair Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track d (Vec d) W}
   {F G : Family ι (Vec d)} {c : Bool}
open Rays.Divide
variable {z₀ : Site d} {ρ : Site d → ℝ}


def Mild (W : Weight R₁) (z : Site d) (F : Family ι (Vec d)) :=
  ∃ G, Moderate W G ∧ ∀ᶠ y in 𝓝 z, ∀ i, F i y = G i y

theorem mild_of_tracks (W : Weight R₁)
    (h : ∀ᶠ z in 𝓝 z₀, (∀ i, SmAt (F i) z) ∧
      ∀ Z : Track d (Vec d) W, Z.limit = z → Jets Z 0 false F) :
    Mild W z₀ F := by
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp h
  obtain ⟨ψ,hψ,_,h₁,_,ht⟩ := (isCompact_singleton (x:=z₀)).exists_contDiff_cutoff_eventuallyEq_one
    ho (singleton_subset_iff.mpr hz)
  let G := fun i ↦ ψ * F i
  have hg (i) : Sm (G i) := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hh : z ∈ tsupport ψ
    · exact hψ.contDiffAt.mul ((hU (ht hh)).1 i)
    refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hh] with w hw
    simp [G,hw]
  refine ⟨G,⟨hg,fun Z ↦ ?_⟩,?_⟩
  · by_cases hh : Z.limit ∈ tsupport ψ
    · exact (Moderate.fixed W hψ).jets Z |>.mul ((hU (ht hh)).2 Z rfl)
    apply (Jets.zero Z 0 false).congr
    filter_upwards [Z.tend.eventually (isClosed_tsupport ψ |>.isOpen_compl |>.eventually_mem hh)]
      with i hi
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hi] with w hw
    simp [G,hw]
  filter_upwards [h₁ z₀ rfl] with w hw i
  simp [G,show ψ w = 1 from hw]

namespace Mild

theorem jets (h : Mild W Z.limit F) : Jets Z 0 false F := by
  obtain ⟨G,hg,he⟩ := h
  apply (hg.jets Z).congr
  filter_upwards [Z.tend.eventually he.eventually_nhds] with i hi
  exact hi.mono fun _ hu ↦ (hu i).symm

theorem deriv (h : Mild W z₀ F) (v : Site d) : Mild W z₀ (fun i ↦ Layer.δ v (F i)) := by
  obtain ⟨G,hg,he⟩ := h
  refine ⟨_,hg.diff v,?_⟩
  filter_upwards [he.eventually_nhds] with z hz i
  exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ)
    (show F i =ᶠ[𝓝 z] G i from hz.mono fun _ h ↦ h i)) v

theorem words (h : Mild W z₀ F) (w : List (Site d)) : Mild W z₀ (fun i ↦ word w (F i)) := by
  induction w with
  | nil => exact h
  | cons v w ih => exact ih.deriv v
end Mild

end Recovery

end RobustWave
