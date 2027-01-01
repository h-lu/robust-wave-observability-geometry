module

public import Solution.WallCovector

/-! Choose a direct light direction, a common launch slice and a local representative of a sharp face. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}


structure Point (B : Body d X) (r : X → ℝ) (f : ℝ × X → ℝ) where
  p : X
  o : Site d
  H : Vec d → ℝ
  F : Site d → ℝ
  ρ : Vec d → ℝ
  v : Vec d
  wall : Prop
  edge : wall → Boundary B p ρ o.2 ∧ 0 < fderiv ℝ F o (0,unitOut B p ρ o.2)
  away : ¬wall → 0 < H o.2
  factor : Factor B r
  profile : ProfileAt r p o.2 H
  smooth : Sm F
  eq : F =ᶠ[𝓝 o] localField p f
  good : GoodDir B p o.2 (fderiv ℝ F o) (fderiv ℝ (fderiv ℝ F) o) v
  launch : Launch B p o.2 v ρ

theorem slice_exists (hx : x ∈ (chartAt (Vec d) p).target)
    (hv : gForm B p x v v = 1) : ∃ ρ, Launch B p x v ρ := by
  let l := gForm B p x v
  refine ⟨fun y ↦ l y - l x, hx,hv,l.contDiff.sub contDiff_const,sub_self _,?_⟩
  rw [(l.hasFDerivAt.sub_const _).fderiv]
  exact hv.trans_ne one_ne_zero

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)

theorem point_exists (hr : Factor B r) (hf : Reg d f) (hu : u₀.2 ∈ B.D)
    (hs : SharpSide B False f u₀) :
    ∃ M : Point B r f, u₀.2 ∈ (chartAt (Vec d) M.p).source ∧ coord M.p u₀ = M.o := by
  obtain ⟨p,hp,hq⟩ := hs
  obtain ⟨_,hz,_,v,hv,hc⟩ := hq
  obtain ⟨H,hH⟩ := hr.profile hz
  obtain ⟨F,hF,he⟩ := extend_germ (f:=localField p f)
    ((target_near hz).mono fun _ h ↦ local_regular h (hf _))
  rw [←he.fderiv_eq,←(he.fderiv (𝕜:=ℝ)).fderiv_eq] at hv
  rw [←he.fderiv_eq] at hc
  by_cases hw : (chartAt (Vec d) p).symm (coord (d:=d) p u₀).2 ∈ frontier B.D
  · obtain ⟨ρ,hρ,hl,hh⟩ := hc hw
    exact ⟨⟨p,coord p u₀,H,F,ρ,v,True,fun _ ↦ ⟨hρ,hl⟩,fun h ↦ (h trivial).elim,hr,
      hH,hF,he,hv,hz,hv.1.1.1,hρ.2.1,hρ.2.2.1,hh⟩,hp,rfl⟩
  obtain ⟨ρ,hρ⟩ := slice_exists hz hv.1.1.1
  have hh : 0 < H (coord (d:=d) p u₀).2 := by
    rw [hH.eval]
    apply hr.inner
    by_contra hn
    exact hw ⟨subset_closure (by simpa [coord,(chartAt _ _).left_inv hp] using hu),hn⟩
  exact ⟨⟨p,coord p u₀,H,F,ρ,v,False,fun h ↦ h.elim,fun _ ↦ hh,hr,hH,hF,he,hv,hρ⟩,hp,rfl⟩

end Rays

end RobustWave
