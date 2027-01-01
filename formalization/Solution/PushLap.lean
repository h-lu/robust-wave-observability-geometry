module

public import Solution.PushBound
public import Solution.JetLap
public import Solution.JetProduct
public import Solution.SlabSmooth

/-! Shifted Laplacian of a localized smooth Dirichlet function, including the region off the flattened patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

namespace Plateau
variable (R : Plateau C)

omit [BorelSpace X] [IsManifold Iₘ ∞ X] in
theorem shifted_off (f : V → ℝ) (hx : x ∈ interior B.D)
    (hn : x ∉ C.P.ψ '' (C.Ω : Set V)) : (R.push f - lap B (R.push f)) x = 0 := by
  have hs := R.supp.trans (interior_subset : interior C.K ⊆ C.K)
  have hc := C.compact.of_isClosed_subset (isClosed_tsupport R.θ) hs
  have hi := hc.image_of_continuousOn (C.P.ψ.continuousOn.mono
    (hs.trans (C.P.src.symm ▸ C.loc)))
  have h : tsupport (R.push f) ⊆ C.P.ψ '' tsupport R.θ := by
    refine closure_minimal (fun z hz ↦ ?_) hi.isClosed
    have ht : z ∈ C.P.ψ.target := by_contra fun hn ↦ hz (R.zero_out hn f)
    refine ⟨C.P.ψ.symm z,subset_tsupport _ ?_,C.P.ψ.right_inv ht⟩
    intro he
    apply hz
    rw [(R.inside ht _).eq_of_nhds,Function.comp_apply,Pi.mul_apply,he,zero_mul]
  have he : R.push f =ᶠ[𝓝 x] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro ht
    obtain ⟨y,hy,rfl⟩ := h ht
    exact hn ⟨_,⟨R.supp hy,(C.P.inner_iff (C.loc (hs hy))).mp hx⟩,rfl⟩
  rw [Pi.sub_apply,he.eq_of_nhds,lap_germ B he]
  simp [lap,hess]

omit [BorelSpace X] in
theorem push_lap (hB : Admissible B) (hy : y ∈ C.P.e.source) (hf : ContDiff ℝ ∞ f) :
    lap B (R.push f) (C.P.ψ y) =
      chartLap B C.P.p ((R.θ * f) ∘ C.P.e.symm) (C.P.e y) := by
  have h := C.P.to_chart hy
  change lap B (R.push f) (C.P.c.symm (C.P.e y)) = _
  rw [hB.lap_chart (C.P.c.map_target h) (R.smooth hf _),C.P.c.right_inv h]
  apply chartLap_germ
  filter_upwards [C.P.e.open_target.mem_nhds (C.P.e.map_source hy)] with z hz
  have h' : C.P.c.symm z ∈ C.P.ψ.target :=
    ⟨C.P.c.map_target (C.P.target hz), by change C.P.c (C.P.c.symm z) ∈ C.P.e.target; rwa [C.P.c.right_inv (C.P.target hz)]⟩
  rw [Function.comp_apply,(R.inside h' f).eq_of_nhds]
  change (R.θ * f) (C.P.e.symm (C.P.c (C.P.c.symm z))) = _
  rw [C.P.c.right_inv (C.P.target hz)]
  rfl

end Plateau

end RobustWave
