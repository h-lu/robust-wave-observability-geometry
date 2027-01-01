module

public import Solution.Eikonal

/-! The sign of incidence distinguishes the prescribed direction from its reflected partner. -/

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

variable {a a₀ c : Phase d} {z : View d} {ρ : Vec d → ℝ}
open scoped Classical
variable {l : Vec d →L[ℝ] ℝ} {σ : ℝ}

namespace Optics
variable {ξ : Vec d} {u₀ : Vec d}

def Direct (B : Body d X) (p : X) (x v : Vec d) (ρ : Vec d → ℝ) (σ : ℝ) :=
  0 < σ * component B p ρ x (label B p x v)

theorem Direct.near [IsManifold (Iₑ d) ∞ X] (hh : Direct B p x v ρ σ)
    (hx : x ∈ (chartAt (Vec d) p).target) (hv : v ≠ 0) :
    ∀ᶠ w in 𝓝 v, Direct B p x w ρ σ :=
  (continuousAt_const.mul ((label_smooth B hx hv).continuousAt.clm_apply
    continuousAt_const)).eventually (lt_mem_nhds hh)

theorem Launch.sign [IsManifold (Iₑ d) ∞ X] (h : Launch B p x v ρ) :
    ∃ σ, σ^2=1 ∧ Direct B p x v ρ σ := by
  have hu := h.discriminant
  rw [label_center B h.center h.nonzero] at hu
  rcases lt_or_gt_of_ne (show component B p ρ x (label B p x v) ≠ 0 from
      fun he ↦ by simp [he] at hu) with hn|hp
  · exact ⟨-1,by norm_num,by simpa [Direct] using hn⟩
  exact ⟨1,one_pow _,by simpa [Direct] using hp⟩

theorem Direct.root (hh : Direct B p x v ρ σ) (hs : σ^2=1) :
    σ * |component B p ρ x (label B p x v)| = component B p ρ x (label B p x v) := by
  let c := component B p ρ x (label B p x v)
  change σ * |c| = c
  have ha : |σ| = 1 := by
    rw [←Real.sqrt_sq_eq_abs,hs,Real.sqrt_one]
  rw [show |c| = σ*c by rw [←abs_of_pos (show 0 < σ*c from hh),abs_mul,ha,one_mul],
    ←mul_assoc,←sq,hs,one_mul]

variable [IsManifold (Iₑ d) ∞ X]

theorem Direct.matching (hh : Direct B p x v ρ σ)
    (hx : x ∈ (chartAt (Vec d) p).target) (hv : v ≠ 0) (hs : σ^2=1) :
    start B p x ρ σ (v,x) = toUnit B p x v := by
  simp only [start,direction,label_center B hx hv,Real.sqrt_sq_eq_abs,hh.root hs,sub_self,zero_smul,
    add_zero]
  exact raise_lower B hx _

theorem Direct.mirror (hh : Direct B p x v ρ σ)
    (hx : x ∈ (chartAt (Vec d) p).target) (hv : v ≠ 0) (hs : σ^2=1) :
    start B p x ρ (-σ) (v,x) = toUnit B p x v -
      (2 * component B p ρ x (label B p x v)) • unitOut B p ρ x := by
  simp only [start,direction,label_center B hx hv,Real.sqrt_sq_eq_abs,neg_mul,hh.root hs]
  rw [show sharp B p x (label B p x v) = toUnit B p x v from raise_lower B hx _]
  module

namespace Lens
variable (L : Lens B p x v ρ σ) (hB : Admissible B)
include L hB

theorem at_base : ∀ᶠ ξ in 𝓝 v, L.velocity (ξ,x) = start B p x ρ σ (ξ,x) :=
  ((continuousAt_id.prodMk_nhds continuousAt_const).eventually (L.wall hB)).mono
    fun _ he ↦ (he L.ok.zero).2.1

theorem direct_base (hh : Direct B p x v ρ σ) :
    ∀ᶠ ξ in 𝓝 v, L.velocity (ξ,x) = toUnit B p x ξ := by
  filter_upwards [L.at_base hB,hh.near L.ok.center L.ok.nonzero,eventually_ne_nhds L.ok.nonzero]
    with ξ he hd hn
  exact he.trans (hd.matching L.ok.center hn L.sign)

theorem direct (hh : Direct B p x v ρ σ) : L.velocity (v,x) = v := by
  simpa [toUnit,L.ok.unit] using (L.direct_base hB hh).self_of_nhds

end Lens

end Optics

end Rays

end RobustWave
