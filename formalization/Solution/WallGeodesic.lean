module

public import Solution.BendEstimate
public import Solution.Excursion

/-! Local convexity of every weakly convex wall for the short segment selected by endpoint inversion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable {ρ : Vec d → ℝ}

theorem Valid.height (h : A.Valid (a,t)) (hρ : Sm ρ) :
    HasDerivAt (fun s ↦ ρ (A.pos (a,s)))
      (fderiv ℝ ρ (A.pos (a,t)) (A.vel (a,t))) t :=
  (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h.point

theorem Valid.bend_rate (h : A.Valid (a,t)) (hρ : Sm ρ) :
    HasDerivAt (fun s ↦ fderiv ℝ ρ (A.pos (a,s)) (A.vel (a,s))) (bend B p ρ (A.tr (a,t))) t := by
  have ht := ((hρ.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt t h.point
  have he := ht.clm_apply h.speed
  rw [Function.comp_apply,map_neg,←sub_eq_add_neg] at he
  exact he

theorem Prepared.tube (h : A.Prepared y) {P : Phase d → Prop}
    (hp : ∀ᶠ b in 𝓝 (y,(0:Vec d)), P b) :
    ∀ᶠ b in 𝓝 (y,y), ∀ t ∈ Icc (0:ℝ) 1, P (A.tr (A.aim b,t)) := by
  suffices hh : ∀ᶠ a in 𝓝 (y,(0:Vec d)), ∀ t ∈ Icc (0:ℝ) 1, P (A.tr (a,t)) from
    h.tend.eventually hh
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s _
  have he := A.regular.continuous.tendsto ((y,0),s)
  rw [h.still] at he
  exact he.eventually hp

def Stays (A : Flight B p x) (a : Phase d) :=
  ∀ t ∈ Icc (0:ℝ) 1, (chartAt (Vec d) p).symm (A.pos (A.aim a,t)) ∈ B.D

theorem Prepared.inside (h : A.Prepared y)
    (hi : (chartAt (Vec d) p).symm y ∈ interior B.D) :
    ∀ᶠ b in 𝓝 (y,y), A.Stays b := by
  have he := ((chartAt (Vec d) p).symm.continuousAt h.1.start).eventually
    (mem_interior_iff_mem_nhds.mp hi)
  exact h.tube (P:=fun b ↦ (chartAt (Vec d) p).symm b.1 ∈ B.D) (continuousAt_fst.eventually he)

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Prepared.wall (hw : WeakWall B) (h : A.Prepared y) (hb : Boundary B p ρ y) :
    ∀ᶠ a in 𝓝 (y,y), (chartAt (Vec d) p).symm a.1 ∈ B.D →
      (chartAt (Vec d) p).symm a.2 ∈ B.D → A.Stays a := by
  have he := h.tube (hb.estimate hB hw)
  have hs := h.tube (P:=fun b ↦ (chartAt (Vec d) p).symm b.1 ∈ B.D ↔ ρ b.1 ≤ 0)
    ((continuousAt_fst (p:=(y,(0:Vec d)))).eventually hb.2.2.2.2)
  filter_upwards [he,hs,h.2.2] with a ha hh hc
  intro hx hy
  have hm := no_excursion (fun t ht ↦ (hc.1 t ht).height hb.2.1)
    (fun t ht ↦ (hc.1 t ht).bend_rate hb.2.1) ha
    ((hh 0 (left_mem_Icc.mpr zero_le_one)).mp (by rw [A.initial,hc.fst]; exact hx))
    ((hh 1 (right_mem_Icc.mpr zero_le_one)).mp (by
      change (chartAt (Vec d) p).symm (A.pos (A.aim a,1)) ∈ B.D
      rw [hc.last]
      exact hy))
  exact fun t ht ↦ (hh t ht).mpr (hm t ht)

end Flight

end Rays

end RobustWave
