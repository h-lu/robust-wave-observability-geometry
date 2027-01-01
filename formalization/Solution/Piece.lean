module

public import Solution.TestCore
public import Solution.MetricBound
public import Mathlib.Topology.Sets.Opens

/-! Compactly contained localizations in the flattened charts. The auxiliary open set need not have regular boundary. Its artificial boundary is separated from the cutoff. -/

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

structure Piece (B : Body (m+1) X) where
  P : Patch B
  χ : X → ℝ
  reg : ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ χ
  supp : tsupport χ ⊆ P.ψ.target
  K : Set V
  compact : IsCompact K
  loc : K ⊆ P.e.source
  small : P.ψ.symm '' tsupport χ ⊆ interior K

namespace Piece
variable (C : Piece B)

def Ω : TopologicalSpace.Opens V := ⟨interior C.K ∩ half m,isOpen_interior.inter (half_open _)⟩

theorem sub : (C.Ω : Set V) ⊆ C.K := inter_subset_left.trans interior_subset

theorem bounded : Bornology.IsBounded (C.Ω : Set V) := C.compact.isBounded.subset C.sub

theorem cl_sub : closure (C.Ω : Set V) ⊆ C.K := closure_minimal C.sub C.compact.isClosed

theorem sub_inner : (C.Ω : Set V) ⊆ C.P.interiorSet := fun _ hy ↦ ⟨C.loc (C.sub hy),hy.2⟩

theorem vanishes (hy : y ∈ C.K) (hh : y ∉ interior C.K) : C.χ (C.P.ψ y) = 0 := by
  by_contra h
  have h' := C.small (mem_image_of_mem _ (subset_tsupport C.χ h))
  have hs : y ∈ C.P.ψ.source := C.P.src.symm ▸ C.loc hy
  rw [C.P.ψ.left_inv hs] at h'
  exact hh h'

theorem visible_supp (h : x ∈ interior B.D) (ht : x ∈ tsupport C.χ) :
    x ∈ C.P.ψ '' (C.Ω : Set V) := by
  have he := C.P.ψ.right_inv (C.supp ht)
  have hs := C.small (mem_image_of_mem C.P.ψ.symm ht)
  refine ⟨C.P.ψ.symm x,⟨hs,(C.P.inner_iff (C.loc (interior_subset hs))).mp ?_⟩,he⟩
  rwa [he]

theorem visible (h : x ∈ interior B.D) (hx : C.χ x ≠ 0) :
    x ∈ C.P.ψ '' (C.Ω : Set V) := C.visible_supp h (subset_tsupport _ hx)

def localize (i : Fin n) (u : X → Vec n) (y : V) :=
  C.χ (C.P.ψ y) * u (C.P.ψ y) i

theorem on_frontier (hB : Admissible B) (i : Fin n) (hu : Test B u) (hy : y ∈ frontier (C.Ω : Set V)) :
    C.localize i u y = 0 := by
  have hk := C.cl_sub hy.1
  unfold localize
  by_cases h : y ∈ interior C.K
  · have h₁ : ¬ 0 < y 0 := fun h' ↦ hy.2 (C.Ω.isOpen.interior_eq.symm ▸
      (show y ∈ C.Ω from ⟨h,h'⟩))
    have h₂ : 0 ≤ y 0 :=
      (closure_minimal (s := (C.Ω : Set V)) (t := {z : V | 0 ≤ z 0})
        (fun z hz ↦ (show 0 < z 0 from hz.2).le)
        (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous)) hy.1
    rw [hu.2 _ ((C.P.wall_iff hB (C.loc hk)).mpr (le_antisymm (not_lt.mp h₁) h₂))]
    simp
  rw [C.vanishes hk h,zero_mul]

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

theorem localize_reg (i : Fin n) (hu : Test B u) (hy : y ∈ C.P.e.source) :
    ContDiffAt ℝ ∞ (C.localize i u) y := by
  have ha := ((C.reg _).comp y (C.P.regψ hy))
  have hb := (((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contMDiff.comp hu.1) _).comp y (C.P.regψ hy)
  exact (contMDiffAt_iff_contDiffAt.mp ha).mul (contMDiffAt_iff_contDiffAt.mp hb)

theorem param : Param (d := m+1) (interior B.D) C.P.ψ (C.Ω : Set V) := by
  have h := C.P.volume_param
  exact ⟨C.Ω.isOpen,h.inj.mono C.sub_inner,h.maps.mono_left C.sub_inner,
    h.reg.mono C.sub_inner,fun _ hy ↦ h.immersion _ (C.sub_inner hy)⟩

theorem factor_cont (hB : Admissible B) : ContinuousOn (areaFactor B C.P.ψ) C.K := by
  intro y hy
  have h := C.loc hy
  exact (((C.P.jac_reg h).continuousAt.abs.mul
    ((hB.density_smooth (C.P.to_chart h)).continuousAt.comp
      (C.P.regE _ h).continuousAt)).continuousWithinAt).congr
    (fun _ hz ↦ C.P.volume_factor (C.loc hz)) (C.P.volume_factor h)

theorem factor_pos (hy : y ∈ C.K) : 0 < areaFactor B C.P.ψ y :=
  Real.sqrt_pos.mpr (gram_pos B (C.P.immersion (C.loc hy))).det_pos

end Piece

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [SecondCountableTopology X]

theorem Admissible.pieces (hB : Admissible B) :
    ∃ T : Finset B.D, ∃ C : T → Piece B, ∀ x ∈ B.D, ∑ i, (C i).χ x = 1 := by
  obtain ⟨T,f,hr,hc,hp,_,hs⟩ := hB.patch_partition
  choose P hP using hp
  have he (i : T) : ∃ C : Piece B, C.χ = f i := by
    have hc' := (hc i).image_of_continuousOn ((P i).ψ.continuousOn_symm.mono (hP i))
    have hsub : (P i).ψ.symm '' tsupport (f i) ⊆ (P i).e.source := by
      rw [← (P i).src]
      exact ((P i).ψ.mapsTo_symm.mono_left (hP i)).image_subset
    obtain ⟨K,hK,hsub,hK'⟩ := exists_compact_between hc' (P i).e.open_source hsub
    exact ⟨⟨P i,f i,hr i,hP i,K,hK,hK',hsub⟩,rfl⟩
  choose C hC using he
  exact ⟨T,C,fun x hx ↦ by simpa only [hC] using hs x hx⟩

end RobustWave
