module

public import Solution.Volume

/-! Comparing two families in different ambient L² spaces on a common smaller measure. All conclusions are independent of representative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
  {μ ν η : Measure A} {p : ℕ → Lp F 2 μ} {v : Lp F 2 μ}
  {q : ℕ → Lp F 2 η} {w : Lp F 2 η} {f g : ℕ → A → F}

theorem l2_restricted_limit (hν : ν ≤ μ) (hp : Tendsto p atTop (𝓝 v))
    (hf : ∀ j, p j =ᵐ[ν] f j) :
    (∀ j, MemLp (f j) 2 ν) ∧
      Tendsto (fun j ↦ l2 ν (f j - ⇑v)) atTop (𝓝 0) := by
  refine ⟨fun j ↦ ((Lp.memLp _).mono_measure hν).ae_eq (hf j),?_⟩
  refine squeeze_zero (fun _ ↦ l2_nonneg _ _) (fun j ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp hp)
  have he : ⇑(p j - v) =ᵐ[ν] (f j - ⇑v) :=
    ((Lp.coeFn_sub _ _).filter_mono (ae_mono hν)).trans
      ((hf j).sub (EventuallyEq.refl _ _))
  rw [← l2_congr he]
  exact (l2_mono hν (Lp.memLp _)).trans_eq (l2_norm_of_rep (EventuallyEq.refl _ _))

theorem l2_restricted_compare (hν : ν ≤ μ) (hη : ν ≤ η)
    (hp : Tendsto p atTop (𝓝 v)) (hq : Tendsto q atTop (𝓝 w))
    (hf : ∀ j, p j =ᵐ[ν] f j) (hg : ∀ j, q j =ᵐ[ν] g j) (he : v =ᵐ[ν] w) :
    (∀ j, MemLp (f j - g j) 2 ν) ∧
      Tendsto (fun j ↦ l2 ν (f j - g j)) atTop (𝓝 0) := by
  obtain ⟨hf',ht⟩ := l2_restricted_limit hν hp hf
  obtain ⟨hg',hs⟩ := l2_restricted_limit hη hq hg
  refine ⟨fun j ↦ (hf' j).sub (hg' j),?_⟩
  have h := ht.add hs
  rw [zero_add] at h
  refine squeeze_zero (fun _ ↦ l2_nonneg _ _) (fun j ↦ ?_) h
  have h₁ := (hf' j).sub ((Lp.memLp v).mono_measure hν)
  have h₂ := (hg' j).sub ((Lp.memLp w).mono_measure hη)
  refine (l2_congr ?_).trans_le (l2_sub_triangle h₁ h₂)
  filter_upwards [he] with x hx
  simp only [Pi.sub_apply,hx,sub_sub_sub_cancel_right]

end RobustWave
