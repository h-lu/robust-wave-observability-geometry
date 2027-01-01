module

public import Solution.ReachArithmetic

/-! Quantitative reachability for a family of local square integrals. Indices may vary both the component count and the solution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Propagation
open Real

variable {ι Y : Type*} {A U V W : Set Y}

structure Readings (ι Y : Type*) where
  mass : ι → Set Y → ℝ
  obs : ℝ → ι → ℝ
  pos : ∀ i A, 0 ≤ mass i A
  nonneg : ∀ M i, 0 ≤ obs M i
  mono : ∀ i, Monotone (mass i)
  empty : ∀ i, mass i ∅ = 0
  union : ∀ i U V, mass i (U ∪ V) ≤ mass i U + mass i V

namespace Readings
variable (D : Readings ι Y)

def Good (U : Set Y) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ M : ℝ, 0 ≤ M → M^2 ≤ t^3 → ∀ i,
    D.mass i U ≤ exp (C*t)*D.obs M i + exp (-t)*D.mass i univ

def Step (A U : Set Y) :=
  ∃ C c ε : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ s : ℝ in atTop,
    ∀ M : ℝ, 0 ≤ M → M^2 ≤ ε*s^3 → ∀ i,
    D.mass i U ≤ exp (C*s)*(D.mass i A+D.obs M i) + exp (-(c*s))*D.mass i univ

theorem good_of_obs (h : ∀ M i, D.mass i U ≤ D.obs M i) : D.Good U := by
  refine ⟨0,le_rfl,fun t _ M _ _ i ↦ ?_⟩
  rw [zero_mul,exp_zero,one_mul]
  exact (h M i).trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (D.pos i _)))

theorem good_empty : D.Good ∅ :=
  D.good_of_obs fun M i ↦ by rw [D.empty i]; exact D.nonneg M i

variable {D}

theorem Good.mono (h : D.Good V) (hs : U ⊆ V) : D.Good U := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun t ht M hm hM i ↦ (D.mono i hs).trans (h _ ht M hm hM i)⟩

theorem Good.union (h : D.Good U) (k : D.Good V) : D.Good (U ∪ V) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨K,hK,k⟩ := k
  refine ⟨max (C*2) (K*2)+1,by positivity,fun t ht M hm hM i ↦ ?_⟩
  have h' : 1 ≤ 2*t := by linarith
  have hM' : M^2 ≤ (2*t)^3 := hM.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  exact (D.union i U V).trans (estimate_union ht (D.pos i _) (D.nonneg M i)
    (h _ h' M hm hM' i) (k _ h' M hm hM' i))

theorem Step.apply (h : D.Step A U) (ha : D.Good A) : D.Good U := by
  obtain ⟨C,c,ε,hC,hc,hε,he⟩ := h
  obtain ⟨K,hK,ha⟩ := ha
  obtain ⟨r,hr⟩ := eventually_atTop.1 he
  let L := max (max 1 r) (max (2/c) (1/ε))
  have hL : 1 ≤ L := le_max_of_le_left (le_max_left _ _)
  have hL' : 0 < L := one_pos.trans_le hL
  have hl : 2 ≤ c*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (le_max_of_le_right (le_max_left _ _) : 2/c ≤ L)
  have hk : 1 ≤ ε*L^3 := by
    have hx : 1 ≤ L*ε := (div_le_iff₀ hε).mp (le_max_of_le_right (le_max_right _ _))
    rw [mul_comm]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide)) hε.le)
  refine ⟨((C+K*(C+c))+1)*L,by positivity,fun t ht M hm hM i ↦ ?_⟩
  have ht' : 0 < t := one_pos.trans_le ht
  have hs : L ≤ L*t := le_mul_of_one_le_right hL'.le ht
  have h₂ : r ≤ L*t := (le_max_of_le_left (le_max_right _ _) : r ≤ L).trans hs
  have h₃ : M^2 ≤ ε*(L*t)^3 := by
    rw [mul_pow,← mul_assoc]
    exact hM.trans (le_mul_of_one_le_left (by positivity) hk)
  have h₄ : 2*t ≤ c*(L*t) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl ht'.le
  have h₅ : t ≤ (C+c)*(L*t) := by
    rw [add_mul]
    linarith [mul_nonneg hC (mul_pos hL' ht').le]
  have h₆ := hM.trans (pow_le_pow_left₀ ht'.le h₅ 3)
  rw [mul_assoc]
  exact combine (hL.trans hs) h₄ ht hC hK (D.pos i _) (D.nonneg M i)
    (ha _ (ht.trans h₅) _ hm h₆ i) (hr _ h₂ _ hm h₃ i)

variable [TopologicalSpace Y] (D)

def reached : Set Y := {x | ∃ U ∈ 𝓝 x, D.Good U}

theorem reached_open : IsOpen D.reached := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,hU,h⟩
  exact (eventually_eventually_nhds.mpr hU).mono fun y hy ↦ ⟨U,hy,h⟩

theorem Good.subset_reached {D : Readings ι Y} (h : D.Good U) (ho : IsOpen U) :
    U ⊆ D.reached := fun _ hx ↦ ⟨U,ho.mem_nhds hx,h⟩

theorem compact (hA : IsCompact A) (h : A ⊆ D.reached) : D.Good A := by
  refine hA.induction_on D.good_empty (fun _ _ hs ht ↦ ht.mono hs)
    (fun _ _ hu hv ↦ hu.union hv) ?_
  intro x hx
  obtain ⟨U,hu,hh⟩ := h hx
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,hh⟩

end Readings
end Propagation

end RobustWave
