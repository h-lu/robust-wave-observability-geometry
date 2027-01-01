module

public import Solution.UniformGain
public import Solution.ThinScale

/-! First contact for arbitrary two-sided moves tending to the identity on a compact state slab. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Game

variable {Y : Type*} {S H T R L F : Set Y} {D : Set (Y × Y × Y)} {y z : Y}
  {Φ : Y × Y → ℝ}

variable [TopologicalSpace Y] {M : ℝ → Set (Y × Y × Y)} {f : Y → ℝ} {K V : Set Y}
    {U : Ultrafilter ℝ} {E : ℝ → Set Y}


def SmallMoves (S : Set Y) (M : ℝ → Set (Y × Y × Y)) :=
  ∀ y ∈ S, ∀ K ∈ 𝓝 y, ∃ V ∈ 𝓝 y, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ z ∈ S, z ∈ V → z ∈ before (M h) K

def Touch (F L : Set Y) (Φ : Y × Y → ℝ) :=
  (∀ z ∈ F ×ˢ L, 0 ≤ Φ z) ∧ ∃ z ∈ F ×ˢ L, Φ z = 0

theorem limit_nonneg (hu : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (ht : ∀ᶠ h in U, Threat F S H (M h) Φ (E h)) (hs : IsClosed S)
    (hm : SmallMoves S M) (hc : ∀ u ∈ F ×ˢ S, ContinuousAt Φ u)
    (hh : ∀ u ∈ F ×ˢ S, Φ u ≤ 0 → H ∈ 𝓝 u.2) :
    ∀ z ∈ F ×ˢ cluster U E, 0 ≤ Φ z := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  by_contra! hn
  have hy' := cluster_subset hs (ht.mono fun _ hi ↦ hi.1) hy
  have hf : ContinuousAt (fun z ↦ Φ (x,z)) y :=
    (hc (x,y) ⟨hx,hy'⟩).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨V,hv,hV⟩ := hm y hy' {u | Φ (x,u) < 0} (hf.eventually (gt_mem_nhds hn))
  have ha := hy _ (inter_mem hv (hh (x,y) ⟨hx,hy'⟩ hn.le))
  obtain ⟨i,hi,hu',z,hz,hz',hH⟩ := (ht.and ((hV.filter_mono hu).and ha)).exists
  obtain ⟨u,v,he,h₁,h₂⟩ := hu' z (hi.1 hz) hz'
  exact (hi.2.2 z hz hH u v he).elim
    (fun h ↦ (not_lt_of_ge (h.2 x hx)) h₁) (fun h ↦ (not_lt_of_ge (h.2 x hx)) h₂)

theorem limit_touch [T2Space Y] (hu : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (ht : ∀ᶠ h in U, Threat F S H (M h) Φ (E h))
    (hf : IsCompact F) (hs : IsCompact S)
    (hm : SmallMoves S M) (hc : ∀ u ∈ F ×ˢ S, ContinuousAt Φ u)
    (hh : ∀ u ∈ F ×ˢ S, Φ u ≤ 0 → H ∈ 𝓝 u.2) :
    Touch F (cluster U E) Φ := by
  have he := limit_nonneg hu ht hs.isClosed hm hc hh
  obtain ⟨f,h⟩ := pick (ht.mono fun _ hi ↦ hi.2.1)
  have ha : ∀ᶠ i in U, f i ∈ F ×ˢ S := (ht.and h).mono fun _ hi ↦
    ⟨hi.2.1.1,hi.1.1 hi.2.1.2⟩
  obtain ⟨x,hx,hd⟩ := compact_limit (hf.prod hs) ha
  have hL : x ∈ F ×ˢ cluster U E :=
    ⟨hx.1,mem_cluster (continuousAt_snd.tendsto.comp hd) (h.mono fun _ hi ↦ hi.1.2)⟩
  have hn := le_of_tendsto ((hc x hx).tendsto.comp hd) (h.mono fun _ hi ↦ hi.2.le)
  exact ⟨he,x,hL,le_antisymm hn (he x hL)⟩

theorem supports_eventually [T2Space Y] [LocallyCompactSpace Y]
    (hf : IsCompact F) (hs : IsCompact S) (hH : IsClosed H) (hT : IsClosed T)
    (hm : SmallMoves S M)
    (hM : ∀ᶠ h in 𝓝[>] (0:ℝ), IsCompact (M h) ∧
      ∀ z ∈ M h, z.2.1 ∈ S ∪ T ∧ z.2.2 ∈ S ∪ T)
    (hc : ∀ u ∈ F ×ˢ S, ContinuousAt Φ u) (hh : ∀ u ∈ F ×ˢ S, Φ u ≤ 0 → H ∈ 𝓝 u.2)
    (hz : z ∈ F) (hy : y ∈ S) (hn : Φ (z,y) < 0)
    (hbad : ∀ L ⊆ S, IsClosed L → Counter S H M L → ¬Touch F L Φ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Supports S H T (M h) y := by
  apply Packet.all_ultra
  intro U hu
  have hy' : y ∈ S ∩ H := ⟨hy,mem_of_mem_nhds (hh (z,y) ⟨hz,hy⟩ hn.le)⟩
  rcases U.em (fun h ↦ Supports S H T (M h) y) with ha|ha
  · exact ha
  have ht : ∀ᶠ h in U, ∃ L, Threat F S H (M h) Φ L := by
    filter_upwards [ha,hM.filter_mono hu] with h hn' hM'
    exact first_stage hM'.2 hz hy hn (fun h ↦ hn' (retain hs hH hT hM'.1 hM'.2 hy' h))
  obtain ⟨E,hE⟩ := pick ht
  exact (hbad (cluster U E) (cluster_subset hs.isClosed (hE.mono fun _ he ↦ he.1))
    (cluster_closed U E) (limit_counter hu hE) (limit_touch hu hE hf hs hm hc hh)).elim

end Game

end RobustWave
