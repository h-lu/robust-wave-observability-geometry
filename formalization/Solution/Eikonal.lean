module

public import Solution.RayOrigin

/-! The actual spatial phase solves the unit eikonal equation and generates the selected geodesic flow. -/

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
namespace Lens
variable (L : Lens B p x v ρ σ) {b : BundleRay d} {j : Lane d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include L hB


def phase (ξ y : Vec d) := L.spatial (ξ,y)

theorem spatial_df :
    ∀ᶠ a in 𝓝 (v,x), ∀ u : Vec d, fderiv ℝ (L.phase a.1) a.2 u =
      gForm B p a.2 (L.velocity a) u := by
  filter_upwards [L.root_near hB,L.root_df hB,(L.info_tends hB).eventually (L.pairing hB)]
    with a ha hd ht
  intro u
  let j := fderiv ℝ L.root a (0,u)
  have he := ht j (hd u).2
  change gForm B p (L.pos (L.info a)) (L.velocity a) (fderiv ℝ L.pos (L.info a) (0,j)) =
    label B p x a.1 j.1 + j.2 at he
  rw [ha.2.1,show fderiv ℝ L.pos (L.info a) (0,j) = u from (hd u).1] at he
  have hh := (ha.1.differentiableAt (by simp)).hasFDerivAt.comp a.2
    ((hasFDerivAt_const (𝕜:=ℝ) a.1 a.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) a.2))
  have hq := ((label B p x a.1).hasFDerivAt.comp a.2 hh.fst).add hh.snd
  rw [he]
  exact DFunLike.congr_fun hq.fderiv u

theorem eikonal :
    ∀ᶠ a in 𝓝 (v,x), SmAt (L.phase a.1) a.2 ∧
      sharp B p a.2 (fderiv ℝ (L.phase a.1) a.2) = L.velocity a ∧
      fderiv ℝ (L.phase a.1) a.2 (L.velocity a) = 1 := by
  filter_upwards [L.regular hB,L.spatial_df hB,
    continuousAt_snd.eventually ((chartAt _ _).open_target.eventually_mem L.ok.center)]
    with a ha hd ht
  have he := ContinuousLinearMap.ext hd
  refine ⟨ha.1.comp a.2 (f:=fun y ↦ (a.1,y)) (contDiffAt_const.prodMk contDiffAt_id),?_,?_⟩
  · rw [he,raise_lower B ht]
  rw [he,ha.2.2]

theorem follow :
    ∀ᶠ b in 𝓝 (v,x,(0:ℝ)), ρ b.2.1 = 0 →
      L.root (b.1,L.pos b) = b.2 ∧ L.velocity (b.1,L.pos b) = L.speed b ∧
      L.spatial (b.1,L.pos b) = label B p x b.1 b.2.1 + b.2.2 := by
  filter_upwards [(L.inverse hB).left] with b h hb
  have he : L.root (b.1,L.pos b) = b.2 := by
    simpa only [beam,hb,root] using h.2
  simp only [he,velocity,info,Prod.mk.eta,spatial,and_self]

theorem travel :
    ∀ᶠ b in 𝓝 (v,x,(0:ℝ)),
      HasDerivAt (fun s ↦ L.pos (b.1,b.2.1,s)) (L.speed b) b.2.2 ∧
      HasDerivAt (fun s ↦ L.speed (b.1,b.2.1,s))
        (-gamma B p (L.pos b) (L.speed b) (L.speed b)) b.2.2 := by
  filter_upwards [L.valid_near hB] with b h
  exact ⟨Stream.Valid.point (a:=(L.emit b).1) (t:=(L.emit b).2) h,Stream.Valid.speed (a:=(L.emit b).1) (t:=(L.emit b).2) h⟩

end Lens

end Optics

end Rays

end RobustWave
