module

public import Solution.ProjectionOrder

/-! Decreasing safe sets and the first finite stage admitting a strictly negative contact. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Game

variable {Y : Type*} {S H T R L F : Set Y} {M : Set (Y × Y × Y)} {y z : Y}
  {Φ : Y × Y → ℝ}


def before (M : Set (Y × Y × Y)) (A : Set Y) :=
  {x | ∃ u v, (x,u,v) ∈ M ∧ u ∈ A ∧ v ∈ A}

def safe (H T : Set Y) (M : Set (Y × Y × Y)) : ℕ → Set Y :=
  Nat.rec (T ∪ H) (fun _ A ↦ T ∪ (H ∩ before M A))

theorem safe_zero (M : Set (Y × Y × Y)) (H T : Set Y) : safe H T M 0 = T ∪ H := rfl
theorem safe_succ (M : Set (Y × Y × Y)) (H T : Set Y) (n : ℕ) :
    safe H T M (n+1) = T ∪ (H ∩ before M (safe H T M n)) := rfl

theorem descending (H T : Set Y) (M : Set (Y × Y × Y)) (n : ℕ) :
    safe H T M (n+1) ⊆ safe H T M n := by
  induction n with
  | zero => exact union_subset_union (Subset.rfl) inter_subset_left
  | succ n ih =>
    rw [safe_succ M _ _ (n+1)]
    rintro y (h | ⟨h,u,v,he,hu,hv⟩)
    · exact Or.inl h
    exact Or.inr ⟨h,u,v,he,ih hu,ih hv⟩

theorem safe_terminal (M : Set (Y × Y × Y)) (H T : Set Y) (n : ℕ) :
    T ⊆ safe H T M n := by
  cases n <;> exact subset_union_left

def Escapes (M : Set (Y × Y × Y)) (R : Set Y) (y : Y) :=
  ∀ u v, (y,u,v) ∈ M → u ∈ R ∨ v ∈ R

def Threat (F S H : Set Y) (M : Set (Y × Y × Y)) (Φ : Y × Y → ℝ) (L : Set Y) :=
  L ⊆ S ∧ (∃ z ∈ F ×ˢ L, Φ z < 0) ∧
  ∀ y ∈ L, y ∈ H → Escapes M {v ∈ L | ∀ x ∈ F, 0 ≤ Φ (x,v)} y

theorem first_stage (hm : ∀ z ∈ M, z.2.1 ∈ S ∪ T ∧ z.2.2 ∈ S ∪ T)
    (hz : z ∈ F) (hy : y ∈ S) (hn : Φ (z,y) < 0) (h : y ∉ ⋂ n, safe H T M n) :
    ∃ L, Threat F S H M Φ L := by
  classical
  let P := fun n ↦ ∃ z ∈ F ×ˢ (S \ safe H T M n), Φ z < 0
  rw [mem_iInter] at h
  obtain ⟨n,hn'⟩ := not_forall.mp h
  have he : ∃ n, P n := ⟨n,(z,y),⟨hz,hy,hn'⟩,hn⟩
  have hh : ∀ n < Nat.find he, ¬P n := fun n h ↦ Nat.find_min he h
  have ht := Nat.find_spec he
  generalize Nat.find he = k at hh ht
  refine ⟨S \ safe H T M k,sdiff_subset,ht,?_⟩
  rintro w ⟨hw,hout⟩ ha
  cases k with
  | zero => exact (hout (Or.inr ha)).elim
  | succ k =>
    have bad (u) (hu : u ∈ S ∪ T) (hb : u ∉ safe H T M k) :
        u ∈ {v ∈ S \ safe H T M (k+1) | ∀ x ∈ F, 0 ≤ Φ (x,v)} := by
      have hs : u ∈ S := hu.resolve_right (fun h ↦ hb (safe_terminal _ _ _ _ h))
      refine ⟨⟨hs,fun h ↦ hb (descending H T M k h)⟩,fun x hx ↦ ?_⟩
      exact not_lt.mp fun h ↦ hh k (Nat.lt_succ_self k) ⟨(x,u),⟨hx,hs,hb⟩,h⟩
    intro u v huv
    by_cases hu : u ∈ safe H T M k
    · exact Or.inr (bad v (hm _ huv).2 fun hv ↦ hout (Or.inr ⟨ha,u,v,huv,hu,hv⟩))
    exact Or.inl (bad u (hm _ huv).1 hu)

end Game

end RobustWave
