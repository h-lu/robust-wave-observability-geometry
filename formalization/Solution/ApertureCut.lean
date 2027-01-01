module

public import Solution.LightFlux
public import Solution.AbsorbLow

/-! Two spatial cutoffs and a nondegenerate early observation interval from the strict diameter inequality. The observation cutoff is supported in the actual open exterior. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}

open Metric

structure Cut (Ω K : Set (Vec d)) (b : ℝ) where
  δ : ℝ
  pos : 0 < δ
  χ : Vec d → ℝ
  ψ : Vec d → ℝ
  reg : Sm χ
  smooth : Sm ψ
  range : Set.range χ ⊆ Icc 0 1
  bounds : Set.range ψ ⊆ Icc 0 1
  one : ∀ x ∈ K, χ x = 1
  support : tsupport χ ⊆ Ω
  outer : tsupport ψ ⊆ Ω \ K
  comp : IsCompact (tsupport χ)
  comp' : IsCompact (tsupport ψ)
  ne : (tsupport χ).Nonempty
  localization : ∀ x, ψ x ≠ 1 → ∃ c : ℝ, χ =ᶠ[𝓝 x] fun _ ↦ c
  gap : diam (tsupport χ) + 4*δ < 2*b

theorem cut_exists (ho : IsOpen Ω) (hK : IsCompact K) (hk : K ⊆ Ω) (hi : K.Nonempty)
    (h : diam K < fullTime b) : Nonempty (Cut Ω K b) := by
  unfold fullTime at h
  let δ := (2*b - diam K) / 8
  have hp : 0 < δ := by unfold δ; linarith
  obtain ⟨χ,hχ,hχ',h1,hc,hs⟩ := hK.exists_contDiff_cutoff
    (ho.inter (isOpen_thickening (δ := δ) (E := K))) (subset_inter hk (self_subset_thickening hp K))
  have hc' : IsCompact (tsupport χ) := hc
  let U := interior (χ ⁻¹' {1})
  have hu : IsOpen U := isOpen_interior
  have hw : tsupport χ \ U ⊆ Ω \ K :=
    fun _ hx ↦ ⟨(hs hx.1).1,fun h' ↦ hx.2 (h1 h')⟩
  obtain ⟨ψ,hψ,hψ',h2,hcψ,hsψ⟩ := (hc'.diff hu).exists_contDiff_cutoff (ho.sdiff hK.isClosed) hw
  have hχK (x) (hx : x ∈ K) : χ x = 1 := interior_subset (h1 hx)
  have hi' : K ⊆ tsupport χ := fun x hx ↦ subset_tsupport _ (show χ x ≠ 0 by simp [hχK _ hx])
  refine ⟨δ,hp,χ,ψ,hχ,hψ,hχ',hψ',hχK,hs.trans inter_subset_left,hsψ,hc,hcψ,
    hi.mono hi',?_,?_⟩
  · intro x hx
    by_cases hx' : x ∈ tsupport χ
    · have hU : x ∈ U := Classical.byContradiction fun hn ↦ hx (interior_subset (h2 ⟨hx',hn⟩))
      exact ⟨1,mem_interior_iff_mem_nhds.mp hU⟩
    exact ⟨0,((isClosed_tsupport χ).isOpen_compl.eventually_mem hx').mono
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
  have hb := (hK.isBounded.thickening (δ := δ))
  have hg := (diam_mono (hs.trans inter_subset_right) hb).trans (diam_thickening_le K hp.le)
  unfold δ at hg ⊢
  linarith

namespace Cut
variable (C : Cut Ω K b)

def early := Icc (-b) (-b+C.δ)

theorem early_sub : C.early ⊆ J b := by
  refine Icc_subset_Icc le_rfl ?_
  linarith [C.pos,C.gap,diam_nonneg (s := tsupport C.χ)]

theorem max_point (e : Vec d) :
    ∃ p ∈ tsupport C.χ, ∀ x ∈ tsupport C.χ, ⟪e,x⟫ ≤ ⟪e,p⟫ :=
  C.comp.exists_isMaxOn C.ne (innerSL ℝ e).continuous.continuousOn

end Cut


end Aperture

end RobustWave
