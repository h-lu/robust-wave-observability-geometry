module

public import Solution.ArcDecrease

/-! Both variations stay in the chosen neighborhood and decrease the test on a common time interval. -/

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

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart


theorem Walks.both (hw : Walks B p g S M r)
    {f : ℝ × X → Vec d} {P : (ℝ × X) → ℝ → Set (ℝ × X)}
    (he : ∀ᶠ a in 𝓝 (r,(0:ℝ)), gForm B p (chartAt (Vec d) p a.1.2) (f a.1) (f a.1) = 1 ∧
      step B p g a.1 (f a.1) a.2 ∈ P a.1 a.2)
    (hs : ∀ y t, P y (-t) = P y t) :
    ∃ V ∈ 𝓝 r, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ S, y ∈ V → y ∈ Game.before (M h) (P y h) := by
  have ht : Tendsto (fun a : (ℝ × X) × ℝ ↦ (a.1,-a.2)) (𝓝 (r,(0:ℝ))) (𝓝 (r,(0:ℝ))) := by
    simpa only [Pi.neg_apply,neg_zero] using (continuousAt_fst (p:=(r,(0:ℝ)))).tendsto.prodMk_nhds
      continuousAt_snd.neg.tendsto
  obtain ⟨V,hv,W,hh,hc⟩ := mem_nhds_prod_iff.mp (hw.and (he.and (ht.eventually he)))
  refine ⟨V,hv,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hh] with h hh'
  intro y hy hy'
  obtain ⟨hm,⟨hu,hp⟩,_,hn⟩ := @hc (y,h) ⟨hy',hh'⟩
  exact ⟨_,_,hm hy _ hu,hp,by simpa only [hs] using hn⟩

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem walk_gain (hg : Agrees B g) (hw : Walks B p g S M (decode p z))
    (hz : z.2 ∈ (chartAt (Vec d) p).target) (hm : (decode p z).2 ∈ B.D)
    (ho : Outward B p z.2 l) (hv : Flex B p z.2 l v)
    (hn : TestValue B p z.2 l H v < 0) :
    Game.Gain S M (test z l H ∘ coord p) (decode p z) := by
  intro K hk
  let r := decode p z
  obtain ⟨c,hc,f,he⟩ := arc_decrease hB hg hz hm ho hv hn hk
  let τ := test z l H ∘ coord p
  let P := fun y t ↦ {w ∈ K | τ w ≤ τ y - c * t^2}
  have ht : Tendsto (fun a : (ℝ × X) × ℝ ↦ (coord (d:=d) p a.1,a.2))
      (𝓝 (r,(0:ℝ))) (𝓝 (z,(0:ℝ))) := by
    have hs : r.2 ∈ (chartAt (Vec d) p).source := (chartAt (Vec d) p).map_target hz
    have hh := ((coord_regular (z:=r) hs).continuousAt.tendsto.comp
      (continuousAt_fst (p:=(r,(0:ℝ)))).tendsto).prodMk_nhds continuousAt_snd.tendsto
    rwa [show coord p r = z from coord_decode hz] at hh
  obtain ⟨V,hV,hV'⟩ := hw.both (P:=P) (f:=f ∘ coord p) (ht.eventually he)
    (by intros; simp [P])
  refine ⟨V,hV,?_⟩
  filter_upwards [hV',self_mem_nhdsWithin] with h hh hh'
  exact ⟨c*h^2,mul_pos hc (sq_pos_of_pos hh'),hh⟩

end Rays

end RobustWave
