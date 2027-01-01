module

public import Solution.LocalChain

/-! Weighted jet bounds pull back under a smooth map, even between different spatial dimensions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

open Rays
open Rays.Waves (Slot)
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [TopologicalSpace Y] [ChartedSpace (Vec n) Y]
    {p : X} {q : Y} {z : ℝ × X} {r : ℝ × Y} {f : ℝ × Y → ℝ} {g : ℝ × X → ℝ}
    {φ : ℝ × X → ℝ × Y}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W} {S : Track n Y W}
    {F : Family ι X} {G : Family ι Y} {m : ℕ} {e : ℤ} {c : Bool}
variable [IsManifold (Iₑ d) ∞ X] [IsManifold (Iₑ n) ∞ Y]


omit [IsManifold (Iₑ n) ∞ Y] in
theorem Bound.sum {α : Type*} {U : α → Family ι X} {s : Finset α}
    (h : ∀ j ∈ s, Bound T e c (U j) m) : Bound T e c (∑ j ∈ s, U j) m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Bound.zero ..
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem Bound.pull (hg : Bound S e c G m) (h : ChartMap d n φ T.limit)
    (hl : S.limit = φ T.limit) (he : ∀ᶠ i in R.l, S.atPt i = φ (T.atPt i)) :
    Bound T e c (fun i ↦ G i ∘ φ) m := by
  have hs : T.smooth (fun i ↦ G i ∘ φ) := by
    filter_upwards [T.tend.eventually h.eventually_nhds,he,hg.reg] with i hi he' hp
    rw [he'] at hp
    exact ChartMap.comp hi hp
  have hv : Grade W e c (T.get (fun i ↦ G i ∘ φ)) :=
    hg.value.congr (he.mono fun i hi ↦ congrArg (G i) hi)
  induction m generalizing G with
  | zero => exact ⟨hs,hv⟩
  | succ m ih =>
    refine Bound.grow hs hv fun v ↦ ?_
    let a := fun j : Slot n ↦ dir T.limit.2 v (readMap S.limit.2 φ j)
    have ha (j : Slot n) : Local (d:=d) (a j) T.limit :=
      (h.read (show (φ T.limit).2 ∈ (chartAt (Vec n) S.limit.2).source by
        rw [←hl]; exact mem_chart_source ..) j).dir (mem_chart_source ..) v
    have hu (j : Slot n) : Bound T e c
        (fun i ↦ a j * (S.next (basisST j) G i ∘ φ)) m := by
      have hx := ih (hg.next (basisST j))
      have hg' := hg.next (basisST j)
      have hr : T.smooth (fun i ↦ S.next (basisST j) G i ∘ φ) := by
        filter_upwards [T.tend.eventually h.eventually_nhds,he,hg'.reg] with i hi he' hp
        rw [he'] at hp
        exact ChartMap.comp hi hp
      have hg'' := hx hr (hg'.value.congr (he.mono fun i hi ↦ congrArg (S.next _ G i) hi))
      simpa only [zero_add,Bool.false_or] using!
        (Bound.fixed T (ha j) m).mul hg''
    apply (Bound.sum (s:=Finset.univ) (fun j _ ↦ hu j)).congr
    filter_upwards [hg.reg,T.source,S.source,he,T.tend.eventually h.eventually_nhds] with i hi hp hq he' ht
    rw [he'] at hi hq
    have hm : ChartMap d n φ (T.atPt i) := ht
    filter_upwards [hm.eventually_nhds,patch hp,hm.self_of_nhds.continuousAt.eventually (patch hq),
      hm.self_of_nhds.continuousAt.eventually hi.eventually_nhds] with y h₁ h₂ h₃ h₄
    simp only [Finset.sum_apply,Pi.mul_apply,Function.comp_apply]
    exact (ChartMap.rule h₂ h₃ h₁ h₄ v).symm

theorem Jets.pull (hg : Jets S e c G) (h : ChartMap d n φ T.limit)
    (hl : S.limit = φ T.limit) (he : ∀ᶠ i in R.l, S.atPt i = φ (T.atPt i)) :
    Jets T e c (fun i ↦ G i ∘ φ) := fun m ↦ (hg m).pull h hl he

end Lorentz.Repair

end RobustWave
