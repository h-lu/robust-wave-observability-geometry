module

public import Solution.ChartTangent

/-! Every lower test for the closed coordinate representative has at least one admissible direction. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}


theorem test_neg_hess (B : Body d X) (p : X) (z : Site d) (l : Cov d) (H : TwoForm (Site d))
    (v : Vec d) : hess B p (-test z l H) z (1,v) (1,v) = -TestValue B p z.2 l H v := by
  have he : (fun a ↦ fderiv ℝ (-test z l H) a (1,v)) =
      -(fun a ↦ fderiv ℝ (test z l H) a (1,v)) := by
    funext a
    rw [fderiv_neg,neg_apply]
    rfl
  rw [hess,he,fderiv_neg,fderiv_neg,neg_apply,neg_apply,test_second,test_first]
  exact (neg_sub_neg _ _).trans (neg_sub _ _).symm

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem witness_one (hF : Stays B b F) (hz : z ∈ chartSet p F)
    (ht : z.1 ∈ Ioo (-b) b) (hs : z.2 ∈ (chartAt (Vec d) p).target) :
    One B p (chartSet p F) z := by
  intro l H hh hl ho
  let r := decode p z
  have hr : r ∈ F := from_chartSet hF.closed hs hz
  have hs' : r.2 ∈ (chartAt (Vec d) p).source := (chartAt (Vec d) p).map_target hs
  have he : coord p r = z := coord_decode hs
  let f := (-test z l H) ∘ coord p
  have hf : localField p f =ᶠ[𝓝 z] -test z l H := coord_germ hs _
  have hd : ContDiffAt ℝ 2 (localField p f) (coord (d:=d) p r) := by
    rw [he]
    exact ((test_reg z l H).neg.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hf
  have hn : fderiv ℝ (localField p f) (coord p r) = -l := by
    rw [he,hf.fderiv_eq,fderiv_neg,test_first]
  have hm : IsLocalMaxOn f F r := by
    have hu := coord_within hs' F
    rw [he] at hu
    filter_upwards [hu.eventually (test_min hh)] with y hy
    change -test z l H (coord p y) ≤ -test z l H (coord p r)
    rw [he]
    exact neg_le_neg hy
  have ho' : Outward B p (coord p r).2 l := by rw [he]; exact ho
  obtain ⟨v,hv,hess⟩ := chart_tangent hB hF hr ht hs' hd hm hn hl ho'
  rw [he,hess_congr hf,test_neg_hess] at hess
  refine ⟨v,?_,neg_nonpos.mp hess⟩
  rw [←he]
  exact hv

end Rays

end RobustWave
