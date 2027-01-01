module

public import Solution.ClusterSets

/-! Strict improvements of both successors cannot occur at a strict local minimum of the limiting losing sets. -/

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


def Gain (S : Set Y) (M : ℝ → Set (Y × Y × Y)) (f : Y → ℝ) (y : Y) :=
  ∀ K ∈ 𝓝 y, ∃ V ∈ 𝓝 y, ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∀ z ∈ S, z ∈ V →
    z ∈ before (M h) {w ∈ K | f w ≤ f z - δ}

def Counter (S H : Set Y) (M : ℝ → Set (Y × Y × Y)) (L : Set Y) :=
  ∀ y ∈ L, H ∈ 𝓝 y → ∀ f : Y → ℝ, (∀ᶠ z in 𝓝 y, ContinuousAt f z) →
    (∀ᶠ z in 𝓝 y, z ∈ L → z ≠ y → f y < f z) → ¬ Gain S M f y

omit [TopologicalSpace Y] in
theorem descent {δ r : ℝ} (hd : 0 < δ) (hb : BddBelow (f '' K)) (ht : Threat F S H D Φ L)
    (hs : V ⊆ H) (hx : ∃ y ∈ L ∩ K, f y < r) (hv : ∀ y ∈ L ∩ K, f y < r → y ∈ V)
    (hg : ∀ y ∈ S, y ∈ V → y ∈ before D {z ∈ K | f z ≤ f y - δ}) : False := by
  let Q := f '' (L ∩ K)
  have hc : BddBelow Q := hb.mono (image_mono inter_subset_right)
  obtain ⟨y,hy,hh⟩ := hx
  have hh' : f y ∈ Q := mem_image_of_mem _ hy
  have hq : sInf Q < min r (sInf Q + δ) :=
    lt_min ((csInf_le hc hh').trans_lt hh) (by linarith)
  obtain ⟨_,⟨z,hz,rfl⟩,hu⟩ := exists_lt_of_csInf_lt ⟨_,hh'⟩ hq
  have hi := hv z hz (lt_min_iff.mp hu).1
  obtain ⟨a,b,he,ha,hb'⟩ := hg z (ht.1 hz.1) hi
  have hf (x) (hx : x ∈ L) (hw : x ∈ K ∧ f x ≤ f z - δ) : False := by
    have hle : sInf Q ≤ f x := csInf_le hc (mem_image_of_mem _ ⟨hx,hw.1⟩)
    linarith [hw.2,(lt_min_iff.mp hu).2]
  exact (ht.2.2 z hz.1 (hs hi) a b he).elim (fun h ↦ hf _ h.1 ha) (fun h ↦ hf _ h.1 hb')

theorem limit_counter [LocallyCompactSpace Y] (hu : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (ht : ∀ᶠ h in U, Threat F S H (M h) Φ (E h)) :
    Counter S H M (cluster U E) := by
  intro y hy hh f hf hm hg
  obtain ⟨K,⟨hk,hkc⟩,he⟩ := (compact_basis_nhds y).mem_iff.mp (hf.and hm)
  have hc : ContinuousOn f K := fun _ hz ↦ (he hz).1.continuousWithinAt
  obtain ⟨V,hv,hg⟩ := hg K hk
  let W := interior (V ∩ H)
  have hw : y ∈ W := mem_interior_iff_mem_nhds.mpr (inter_mem hv hh)
  have hq := (hkc.diff (show IsOpen W from isOpen_interior)).inter_right (cluster_closed U E)
  obtain ⟨r,hr,hp⟩ := hq.exists_forall_le' (hc.mono (inter_subset_left.trans sdiff_subset))
    (a:=f y) (fun z hz ↦ (he hz.1.1).2 hz.2 (fun h ↦ hz.1.2 (h.symm ▸ hw)))
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  have hsep : ∀ᶠ i in U, ∀ z ∈ E i, z ∈ K \ W → b < f z := by
    apply cluster_uniform (hkc.diff (show IsOpen W from isOpen_interior))
    intro z hz hz'
    exact (he hz'.1).1.eventually (lt_mem_nhds (hb'.trans_le (hp z ⟨hz',hz⟩)))
  have hh' := hy _ (inter_mem hk (hf.self_of_nhds.eventually (gt_mem_nhds hb)))
  obtain ⟨i,hi,⟨c,hc'⟩,hs,δ,hδ,hd⟩ := (ht.and (hh'.and
    (hsep.and (hg.filter_mono hu)))).exists
  apply descent (f:=f) hδ (hkc.bddBelow_image hc) hi
    (show W ⊆ H from interior_subset.trans inter_subset_right)
    ⟨c,⟨hc'.1,hc'.2.1⟩,hc'.2.2⟩ _ (fun z hz h ↦ hd z hz (interior_subset h).1)
  intro z hz hlt
  by_contra hn
  exact hlt.not_ge (hs z hz.1 ⟨hz.2,hn⟩).le

end Game

end RobustWave
