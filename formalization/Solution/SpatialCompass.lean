module

public import Solution.LaunchNeighborhood
public import Solution.PanelRecovery

/-! Fixed chart frames and a common tangential wall parametrization for all localization radii. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Rays.Ortho Rays.Optics
variable {ρ : Vec (d+1) → ℝ}


def cross (A : Basis B p x ρ) : Directions (d+1) d where
  D i y := A.F y (A.axis.axes (axis i))
  reg _ := A.reg.clm_apply contDiff_const

omit [IsManifold Iₘ ∞ X] in
theorem cross_free (A : Basis B p x ρ) (hi : Iso B p y (A.F y)) : (cross A).Free y := by
  intro a
  let v : Vec d := WithLp.toLp 2 a
  refine ⟨gForm B p y (A.F y (A.axis.axes v)),fun i ↦ ?_⟩
  simp [cross,hi _ _,A.axis.axes.inner_map_map,axis,EuclideanSpace.inner_single_right,v]

structure Compass (B : Body (d+1) X) (r : X → ℝ) where
  p : X
  R : Vec (d+1) → ℝ
  ρ : Vec (d+1) → ℝ
  U : Basis B p (chartAt (Vec (d+1)) p p) ρ
  P : Model (d+1)
  down : Vec (d+1) → Vec d
  up : Vec d → Vec (d+1)
  reg_down : ContDiff ℝ ∞ down
  reg_up : ContDiff ℝ ∞ up
  M : ℝ
  pos : 0 < M
  factor : Factor B r
  start : ∀ᶠ y in 𝓝 (chartAt (Vec (d+1)) p p),
    ProfileAt r p y R ∧ MatchesAt B p P y ∧
    (Iso B p y (U.F y) ∧ U.F y U.axis.normal = unitOut B p ρ y) ∧
    (R y = 0 → Tangent R y (cross U) ∧ fderiv ℝ R y (U.F y U.axis.normal) = -1) ∧
    (|R y| ≤ M⁻¹ → R (up (down y)) = 0 ∧ dist (up (down y)) y ≤ M * |R y|)

theorem minus_boundary (hB : Admissible B) (hr : Factor B r) (h : ProfileAt r p x R)
    (he : R x = 0) : Boundary B p (-R) x := by
  refine ⟨h.target,h.reg.neg,by simp [he],?_,?_⟩
  · rw [fderiv_neg,neg_ne_zero]
    intro hz
    have ht := h.unit hB hr he
    rw [hz,zero_apply] at ht
    exact zero_ne_one ht
  filter_upwards [h.near] with y hy
  rw [Pi.neg_apply,hy.eval,neg_nonpos]
  exact ⟨fun h ↦ hr.nonnegative h,fun hn ↦ by_contra fun hc ↦ hn.not_gt (hr.outer _ hc)⟩

theorem compass (hB : Admissible B) (hr : Factor B r) (hp : p ∈ B.D) :
    ∃ A : Compass B r, A.p = p := by
  let x := cₚ p
  have hx : x ∈ (cₚ).target := mem_chart_target _ _
  obtain ⟨R,hR⟩ := hr.profile hx
  obtain ⟨P,hP⟩ := model_exists hB hx
  by_cases he : R x = 0
  · let v := chartGrad B p R x
    have hv : gForm B p x v v = 1 :=
      (sharp_apply B hx _ _).trans (hR.unit hB hr he)
    have hb := minus_boundary hB hr hR he
    have hl : Launch B p x v (-R) :=
      ⟨hx,hv,hb.2.1,hb.2.2.1,by rw [fderiv_neg,neg_apply,hR.unit hB hr he]; norm_num⟩
    obtain ⟨U⟩ := basis_exists hB hl
    obtain ⟨J⟩ := straight hR.reg he (hR.unit hB hr he)
    obtain ⟨u,w,M,hu,hw,hM,hv'⟩ := J.projection
    have ht : Tangent R x (cross U) := by
      refine ⟨hR.reg,he,fun h ↦ hl.normal (by rw [fderiv_neg,h,neg_zero]),?_⟩
      filter_upwards [U.tangent hl] with y hy _ i
      have hh := hy (axis i)
      rw [fderiv_neg,neg_apply,neg_eq_zero] at hh
      exact hh
    refine ⟨⟨p,R,-R,U,P,u,w,hu,hw,M,hM,hr,?_⟩,rfl⟩
    filter_upwards [hR.near,hP,U.metric,ht.near,hb.near,hv'] with y hh hm hi hτ hb' hw'
    refine ⟨hh,hm,hi,fun hz ↦ ⟨hτ hz,?_⟩,fun _ ↦ hw'⟩
    rw [hi.2]
    exact hh.slope hB hr (hb' (by simp [hz]))
  have ha : 0 < R x := lt_of_le_of_ne (by
    rw [hR.eval]; apply hr.nonnegative; simpa [x] using hp) (Ne.symm he)
  let v := axis (0 : Fin (d+1))
  have hn : v ≠ 0 := by simp [v,axis]
  obtain ⟨ρ,hρ⟩ := slice_exists hx (toUnit_unit B hx hn)
  obtain ⟨U⟩ := basis_exists hB hρ
  let M := (R x/2)⁻¹
  have hm : M⁻¹ < R x := by rw [show M⁻¹ = _ from inv_inv _]; linarith
  refine ⟨⟨p,R,ρ,U,P,fun _ ↦ 0,fun _ ↦ 0,contDiff_const,contDiff_const,M,
    by unfold M; positivity,hr,?_⟩,rfl⟩
  filter_upwards [hR.near,hP,U.metric,hR.reg.continuous.continuousAt.eventually (lt_mem_nhds hm),
    hR.reg.continuous.continuousAt.eventually_ne he] with y hh hg hi hl hne
  exact ⟨hh,hg,hi,fun h ↦ (hne h).elim,fun h ↦ (hl.not_ge ((le_abs_self _).trans h)).elim⟩

end Recovery

end RobustWave
