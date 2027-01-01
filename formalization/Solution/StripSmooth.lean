module

public import Solution.EdgeWord
public import Mathlib.Topology.TietzeExtension

/-! Smooth extension across the zero-depth set in arbitrary manifold charts, with every directional derivative equal to zero there. -/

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

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}
open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ}
  {Y : ι → Site d} {L₁ : ι → Site n} {U : Depot G r A}
  {V : Kit G r A n} {Q₀ : Anchor G} {H₀ : Family ι X} {u : ι → Coeff G r A}
  {y : Coeff G r A} {j₀ : ℕ} {t₁ : ι → ℕ} {D₀ : Mode d n}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

namespace Scope
variable (S : Scope Q₀ r A)

theorem edge_chart (ha : S.Arranged p₀) (hf : Q₀.Fades)
    (hp : z.2 ∈ (chartAt (Vec d) p).target) (hq : decode p z ∈ S.strip)
    (hu : f = S.rawWave p₀ ∨ f = S.rawShift p₀) :
    ContDiffAt ℝ ∞ (localField p (S.patched p₀ f)) z ∧
    (G.depth (decode p z) ≤ 0 → ∀ w : List (Site d), word w (localField p (S.patched p₀ f)) z = 0) := by
  have he := (target_near hp).and ((decode_regular hp).continuousAt.eventually
    (S.open_strip.eventually_mem hq))
  obtain ⟨ε,hε,hb⟩ := nhds_basis_closedBall.mem_iff.mp he
  let D := G.depth ∘ decode (d:=d) p
  have hc : ContinuousOn D (closedBall z ε) := fun _ hy ↦
    (G.cont.continuousAt.comp (decode_regular (hb hy).1).continuousAt).continuousWithinAt
  obtain ⟨H,hH⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
    (⟨_,hc.domRestrict⟩ : C(↥(closedBall z ε),ℝ))
  have hx (y : Site d) (hy : y ∈ ball z ε) : H y = D y :=
    DFunLike.congr_fun hH ⟨y,ball_subset_closedBall hy⟩
  have hg : Glues (ball z ε) H (localField p (S.cut p₀ f)) := by
    refine ⟨isOpen_ball,H.continuous,?_,?_⟩
    · intro y hy hd
      rw [hx _ hy] at hd
      obtain ⟨h₁,h₂⟩ := hb (ball_subset_closedBall hy)
      refine local_regular h₁ (S.cut_local h₂ hd ?_).reg
      intro hz
      rcases hu with rfl|rfl
      · exact (ha.solve hz).1
      · exact (ha.solve hz).2.1
    · intro y hy hd v hv hi w
      rw [hx _ hy] at hd
      obtain ⟨h₁,h₂⟩ := hb (ball_subset_closedBall hy)
      apply S.word_limit ha hf h₁ h₂ hd v hv _ hu w
      filter_upwards [hv (isOpen_ball.mem_nhds hy),hi] with a ha hi
      exact lt_of_lt_of_eq hi (hx _ ha)
  have hi : localField p (S.patched p₀ f) =ᶠ[𝓝 z] byZero H (localField p (S.cut p₀ f)) := by
    filter_upwards [ball_mem_nhds z hε] with y hy
    rw [byZero,hx y hy]
    rfl
  refine ⟨(hg.smooth.contDiffAt (ball_mem_nhds z hε)).congr_of_eventuallyEq hi,?_⟩
  intro hd w
  rw [(word_congr hi w).eq_of_nhds,hg.words (mem_ball_self hε)]
  exact zero_else ((hx z (mem_ball_self hε)).trans_le hd) _

theorem patch_reg (ha : S.Arranged p₀) (hf : Q₀.Fades)
    (hq : q ∈ S.strip) (hu : f = S.rawWave p₀ ∨ f = S.rawShift p₀) :
    ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ (S.patched p₀ f) q := by
  have hp : q.2 ∈ (chartAt (Vec d) q.2).source := mem_chart_source _ _
  have hs : (coord (d:=d) q.2 q).2 ∈ (chartAt (Vec d) q.2).target :=
    (chartAt _ _).map_source hp
  have hc := (S.edge_chart ha hf hs (by rw [decode_coord hp]; exact hq) hu).1
  exact (coord_regular_comp hp hc).congr_of_eventuallyEq (decode_germ hp _).symm

end Scope

end Rays

end RobustWave
