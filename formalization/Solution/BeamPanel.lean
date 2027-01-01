module

public import Solution.PanelGeometry

/-! Compact chart data, cone tolerances and scale thresholds valid for every pencil in one patch. -/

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

namespace Scene
variable (C : Scene B r f A)


structure Panel where
  U : Ortho.Basis B C.p C.o.2 C.ρ
  G : C.Guide U
  V : C.WallMap
  c : ℝ
  K : ℝ
  δ : ℝ
  rad : ℝ
  N : ℝ
  n : ℕ
  pos : 0 < c
  scale : 0 < K
  aperture : 0 < δ
  radius : 0 < rad
  large : 2 ≤ N
  order : 10 ≤ n
  smooth : ∀ z ∈ closedBall C.o rad, C.AtPoint U V z
  coverage : ∀ ξ, dist ξ C.v ≤ δ → ∀ z ∈ closedBall C.o rad, C.AtLabel ξ z
  reach : ∀ ξ, dist ξ C.v ≤ δ → ∀ a ∈ closedBall C.o rad, ∀ b ∈ closedBall C.o rad,
    C.Bound ξ a b c K
  ordered : ∀ z ∈ closedBall C.o rad, ∀ k m, N ≤ k → N*|m| ≤ k → G.Qualified δ ⟨z,k,m⟩
  mesh : ∀ a : Guide.Setup d, G.Qualified δ a → N ≤ a.k → a.z ∈ closedBall C.o rad →
    ∀ y ∈ closedBall C.o rad, dist y a.z ≤ (a.k^n)⁻¹ → G.Consistent a y

theorem panel [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) : Nonempty C.Panel := by
  obtain ⟨U⟩ := Ortho.basis_exists hB C.launch
  obtain ⟨G⟩ := C.guide U hB
  obtain ⟨V⟩ := C.wallMap hB
  obtain ⟨c,hc,K,hK,he⟩ := C.reach hB
  have tl : Tendsto (fun j : Vec d × Site d × Site d ↦ (j.1,j.2.2))
      (𝓝 (C.v,C.o,C.o)) (𝓝 (C.v,C.o)) := continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  have hq : ∀ᶠ j in 𝓝 (C.v,C.o,C.o), C.Bound j.1 j.2.1 j.2.2 c K ∧ C.AtLabel j.1 j.2.2 :=
    he.and (tl.eventually (C.at_label hB))
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp hq
  obtain ⟨N,hN,hz⟩ := G.qualified hB (by positivity : 0 < ε/2)
  obtain ⟨μ,hμ,hp⟩ := Metric.eventually_nhds_iff.mp ((C.at_point hB U V).and hz)
  let R := min (ε/2) (μ/2)
  have hr : 0 < R := by unfold R; positivity
  have ht (z) (hz : z ∈ closedBall C.o R) : dist z C.o < ε ∧ dist z C.o < μ := by
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp (mem_closedBall.mp hz)
    constructor <;> linarith
  have hb (ξ) (hξ : dist ξ C.v ≤ ε/2) (a) (ha : a ∈ closedBall C.o R)
      (b) (hb : b ∈ closedBall C.o R) : C.Bound ξ a b c K ∧ C.AtLabel ξ b := by
    apply hh (y:=(ξ,a,b))
    rw [Prod.dist_eq,Prod.dist_eq]; dsimp only
    exact max_lt (by linarith) (max_lt (ht a ha).1 (ht b hb).1)
  obtain ⟨n,hn,hm⟩ := G.mesh (ε/2) (isCompact_closedBall C.o R) (convex_closedBall ..)
  refine ⟨⟨U,G,V,c,K,ε/2,R,max N n,n,hc,hK,by positivity,hr,hN.trans (le_max_left ..),hn,
    fun z h ↦ (hp (ht z h).2).1,fun ξ hξ z h ↦ (hb ξ hξ z h z h).2,
    fun ξ hξ a ha b hb' ↦ (hb ξ hξ a ha b hb').1,?_,?_⟩⟩
  · intro z h k m hk hs
    exact (hp (ht z h).2).2 k m ((le_max_left ..).trans hk)
      ((mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)).trans hs)
  intro a h hk
  exact hm a h ((le_max_right ..).trans hk)

end Scene

end Rays

end RobustWave
