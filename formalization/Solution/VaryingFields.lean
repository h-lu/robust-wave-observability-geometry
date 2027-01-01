module

public import Solution.VaryingSum

/-! Polynomially many columns retain both their quotient estimates and the rapid defect, even on bands with changing index sets. -/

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
namespace ApproxField

theorem sum_all (ht : Thin R) (hr : Loc d r T.limit)
    (ha : Poly R (fun i ↦ ((t i).card:ℝ)))
    (he : ∀ u : ι → I, ApproxField B r T c₁ V₀ (fun i ↦ Y i (u i))) :
    ApproxField B r T c₁ V₀ (fun i ↦ ∑ j ∈ t i, Y i j) := by
  refine ⟨Jets.varying ht ha (fun u ↦ (he u).field),?_⟩
  let D i j := Repair.defect B (r*Y i j) (V₀ i)
  apply (Jets.varying (Y:=D) ht ha (fun u ↦ (he u).defect)).congr
  have hh : ∀ᶠ i in R.l, ∀ j, Loc d (r*Y i j) (T.atPt i) :=
    across ht fun u ↦ ((Jets.fixed T hr).mul (he u).field).reg
  filter_upwards [hh] with i hi
  have hs : ∀ᶠ z in 𝓝 (T.atPt i), ∀ j ∈ t i, Loc d (r*Y i j) z :=
    (t i).finite_toSet.eventually_all.mpr fun j _ ↦ (hi j).eventually_nhds
  filter_upwards [hs] with z hz
  simp only [Finset.sum_apply,D,Finset.mul_sum]
  exact (defect_sum hz B (V₀ i)).2.symm

theorem varying (ht : Thin R) (hr : Loc d r T.limit)
    (ha : Poly R (fun i ↦ ((t i).card:ℝ)))
    (he : ∀ u : ι → I, (∀ᶠ i in R.l, u i ∈ t i) →
      ApproxField B r T c₁ V₀ (fun i ↦ Y i (u i))) :
    ApproxField B r T c₁ V₀ (fun i ↦ ∑ j ∈ t i, Y i j) := by
  classical
  let G i j := if j ∈ t i then Y i j else 0
  have hh (u : ι → I) : ApproxField B r T c₁ V₀ (fun i ↦ G i (u i)) := by
    rcases ht.split (fun i ↦ u i ∈ t i) with hu|hu
    · exact (he u hu).congr (hu.mono fun _ h ↦ EventuallyEq.of_eq (ite_eq_left h).symm)
    exact off (hu.mono fun _ h ↦ EventuallyEq.of_eq (ite_eq_right h))
  apply (sum_all (Y:=G) ht hr ha hh).congr
  exact Eventually.of_forall fun i ↦ EventuallyEq.of_eq (Finset.sum_congr rfl
    fun j hj ↦ ite_eq_left hj)

end ApproxField

end Lorentz.Repair

end RobustWave
