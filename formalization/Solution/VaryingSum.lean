module

public import Solution.ApproximateField
public import Solution.MovingSums

/-! Weighted estimates for a polynomially growing finite sum of smooth germs in manifold charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w u' v : ℝ × X → ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D R₀ D₀ E₀ W₀ : Family ι X}

variable {T : Track d X W}


open Packet
variable {I : Type*} {t : ι → Finset I} {Y : ι → I → ℝ × X → ℝ}

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [MeasurableSpace X] in
theorem across (h : Thin R) {P : ι → I → Prop} (he : ∀ u : ι → I, ∀ᶠ i in R.l, P i (u i)) :
    ∀ᶠ i in R.l, ∀ j, P i j := by
  rcases h.split (fun i ↦ ∀ j, P i j) with h₀|h₀
  · exact h₀
  exfalso
  have := h.live
  obtain ⟨u,hu⟩ := h.pick (h₀.mono fun _ hh ↦ not_forall.mp hh)
  obtain ⟨i,hi,hi'⟩ := (hu.and (he u)).exists
  exact hi hi'

omit [T2Space X] [MeasurableSpace X]

theorem dir_sum {g : I → ℝ × X → ℝ} {t : Finset I} (hg : ∀ i ∈ t, Loc d (g i) z)
    (hp : z.2 ∈ (chartAt (Vec d) p).source) (v : ℝ × Vec d) :
    Loc d (∑ j ∈ t, g j) z ∧ dir p v (∑ j ∈ t, g j) =ᶠ[𝓝 z] ∑ j ∈ t, dir p v (g j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨Local.const 0,EventuallyEq.of_eq (dir_const _ _ _)⟩
  | @insert a t ha ih =>
    have h := hg a (Finset.mem_insert_self ..)
    obtain ⟨hs,he⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    refine ⟨h.add hs,?_⟩
    filter_upwards [patch hp,h.eventually_nhds,hs.eventually_nhds,he] with y hy h₁ h₂ hh
    rw [dir_add h₁ h₂ hy,hh,Pi.add_apply]

theorem Jets.varying (ht : Thin R) (ha : Poly R (fun i ↦ ((t i).card:ℝ)))
    (he : ∀ u : ι → I, Jets T e₁ c₁ (fun i ↦ Y i (u i))) :
    Jets T e₁ c₁ (fun i ↦ ∑ j ∈ t i, Y i j) := by
  intro n
  induction n generalizing Y
  all_goals
    have hs : ∀ᶠ i in R.l, ∀ j, Loc d (Y i j) (T.atPt i) :=
      across ht fun u ↦ (he u).reg
    have hr : T.smooth (fun i ↦ ∑ j ∈ t i, Y i j) := by
      filter_upwards [hs,T.source] with i hi hp
      exact (dir_sum (fun _ _ ↦ hi _) hp 0).1
    have hv : Grade W e₁ c₁ (T.get fun i ↦ ∑ j ∈ t i, Y i j) := by
      unfold Track.get; simp only [Finset.sum_apply]
      exact moving_grade ha (f:=fun i j ↦ Y i j (T.atPt i)) fun u ↦ (he u).value
    try exact ⟨hr,hv⟩
  rename_i n ih
  apply Bound.grow hr hv
  intro v
  apply (ih (Y:=fun i j ↦ dir T.limit.2 v (Y i j)) (fun u ↦ (he u).next v)).congr
  filter_upwards [hs,T.source] with i hi hp
  exact (dir_sum (t:=t i) (fun _ _ ↦ hi _) hp v).2.symm

end Lorentz.Repair

end RobustWave
