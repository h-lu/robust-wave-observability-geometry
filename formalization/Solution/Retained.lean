module

public import Solution.TwoMoves

/-! Compactness turns survival of every finite stage into actual two-sided continuation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Game

variable {Y : Type*} {S H T R L F : Set Y} {M : Set (Y × Y × Y)} {y z : Y}
  {Φ : Y × Y → ℝ}


variable [TopologicalSpace Y] [T2Space Y]

def Supports (S H T : Set Y) (M : Set (Y × Y × Y)) (y : Y) :=
  ∃ R, IsCompact R ∧ R ⊆ S ∩ H ∧ y ∈ R ∧ ∀ u ∈ R, u ∉ T → u ∈ before M (T ∪ R)

theorem safe_closed (hh : IsClosed H) (ht : IsClosed T) (hm : IsCompact M)
    (n : ℕ) : IsClosed (safe H T M n) := by
  induction n with
  | zero => exact ht.union hh
  | succ n ih =>
    rw [safe_succ]
    refine ht.union (hh.inter ?_)
    have he : before M (safe H T M n) = Prod.fst '' (M ∩ Prod.snd ⁻¹'
        (safe H T M n ×ˢ safe H T M n)) := by
      ext x
      constructor
      · rintro ⟨u,v,h,hu,hv⟩
        exact ⟨(x,u,v),⟨h,hu,hv⟩,rfl⟩
      rintro ⟨⟨_,u,v⟩,⟨h,hu,hv⟩,rfl⟩
      exact ⟨u,v,h,hu,hv⟩
    rw [he]
    exact ((hm.inter_right ((ih.prod ih).preimage continuous_snd)).image continuous_fst).isClosed

theorem retain (hS : IsCompact S) (hH : IsClosed H) (hT : IsClosed T)
    (hm : IsCompact M) (he : ∀ z ∈ M, z.2.1 ∈ S ∪ T ∧ z.2.2 ∈ S ∪ T)
    (hy : y ∈ S ∩ H) (h : y ∈ ⋂ n, safe H T M n) : Supports S H T M y := by
  let K := ⋂ n, safe H T M n
  let R := S ∩ H ∩ K
  have hc := safe_closed hH hT hm
  refine ⟨R,(hS.inter_right hH).inter_right (isClosed_iInter hc),inter_subset_left,
    ⟨hy,h⟩,?_⟩
  rintro x ⟨hx,hk⟩ ht
  let Q (n : ℕ) := M ∩ {z | z.1 = x} ∩
    Prod.snd ⁻¹' (safe H T M n ×ˢ safe H T M n)
  have hq (n) : IsCompact (Q n) :=
    (hm.inter_right (isClosed_eq continuous_fst continuous_const)).inter_right
      (((hc n).prod (hc n)).preimage continuous_snd)
  have hne (n) : (Q n).Nonempty := by
    have hm := mem_iInter.mp hk (n+1)
    rw [safe_succ] at hm
    obtain ⟨_,u,v,hu,hu',hv'⟩ := hm.resolve_left ht
    exact ⟨(x,u,v),⟨hu,rfl⟩,hu',hv'⟩
  have hd (n) : Q (n+1) ⊆ Q n :=
    inter_subset_inter Subset.rfl (preimage_mono (prod_mono (descending H T M n) (descending H T M n)))
  obtain ⟨⟨z,u,v⟩,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Q
    hd hne (hq 0) (fun n ↦ (hq n).isClosed)
  have hb := (mem_iInter.mp hz 0).1
  obtain ⟨ha,(rfl : z=x)⟩ := hb
  have hi (u) (hu : u ∈ S ∪ T) (hs : ∀ n, u ∈ safe H T M n) : u ∈ T ∪ R := by
    have hu' := hs 0
    rw [safe_zero] at hu'
    by_cases ht' : u ∈ T
    · exact Or.inl ht'
    exact Or.inr ⟨⟨hu.resolve_right ht',hu'.resolve_left ht'⟩,mem_iInter.mpr hs⟩
  exact ⟨u,v,ha,hi u (he _ ha).1 (fun n ↦ (mem_iInter.mp hz n).2.1),
    hi v (he _ ha).2 (fun n ↦ (mem_iInter.mp hz n).2.2)⟩

end Game

end RobustWave
