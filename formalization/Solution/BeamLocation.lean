module

public import Solution.ShortControl
public import Solution.RingTrajectory

/-! An interior unit-speed diameter segment and a smooth cutoff equal to one in a tube around the segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Beam
open Layer Layers Metric Real
local notation "Sm" => ContDiff ℝ ∞
variable {d n : ℕ} {i : Fin n} {Ω K : Set (Vec d)} {e c x : Vec d}
  {b a t s : ℝ} {z : ℝ × Vec d} {φ : Vec d → ℝ} {χ f g : ℝ × Vec d → ℝ}

def track (b : ℝ) (c e : Vec d) (t : ℝ) := c + (t+b) • e
def offset (b : ℝ) (c e : Vec d) (z : ℝ × Vec d) := z.2 - track b c e z.1

theorem short_chord (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b)
    (ht : fullTime b < diam K) :
    ∃ c e : Vec d, ‖e‖ = 1 ∧ ∀ t ∈ J b, track b c e t ∈ interior K := by
  have he : diam (interior K) = diam K := by
    rw [← diam_closure (interior K),hc.closure_interior_eq_closure_of_nonempty_interior hi,
      diam_closure]
  unfold fullTime at ht
  obtain ⟨c,hc',y,hy,hd⟩ : ∃ c ∈ interior K, ∃ y ∈ interior K, 2*b < dist c y := by
    by_contra! h
    exact ht.not_ge (he.symm.trans_le (diam_le_of_forall_dist_le (by positivity) h))
  rw [dist_comm,dist_eq_norm] at hd
  have hp : 0 < ‖y-c‖ := (by positivity : 0 < 2*b).trans hd
  refine ⟨c,‖y-c‖⁻¹ • (y-c),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  intro t ht'
  have hθ : (t+b)/‖y-c‖ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht'.1]) hp.le,(div_le_one hp).mpr (by linarith [ht'.2])⟩
  rw [track,smul_smul,← div_eq_mul_inv,add_comm,← AffineMap.lineMap_apply_module']
  exact hc.interior.lineMap_mem hc' hy hθ

structure Tube (K : Set (Vec d)) (b : ℝ) (c e : Vec d)
    (φ : Vec d → ℝ) (χ : ℝ × Vec d → ℝ) : Prop where
  unit : ‖e‖ = 1
  start : c ∈ interior K
  bump : Sm φ
  value : φ 0 = 1
  reg : Sm χ
  supp : tsupport χ ⊆ univ ×ˢ interior K
  near : ∀ z : ℝ × Vec d, z.1 ∈ J b → offset b c e z ∈ tsupport φ →
    ∀ᶠ y in 𝓝 z, χ y = 1

theorem tube (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b)
    (ht : fullTime b < diam K) : ∃ c e φ χ, Tube K b c e φ χ := by
  obtain ⟨c,e,he,h⟩ := short_chord hc hi hb ht
  let u := fun (z : ℝ × Vec d) ↦ (z.1,z.2 + track b c e z.1)
  have hu : Continuous u := by unfold u track; fun_prop
  let A := J b ×ˢ ({0} : Set (Vec d))
  have hA : IsCompact A := isCompact_Icc.prod isCompact_singleton
  have ha (t : ℝ) (ht : t ∈ J b) : u (t,0) ∈ univ ×ˢ interior K :=
    ⟨mem_univ _,by simpa [u] using h t ht⟩
  have hs : u '' A ⊆ univ ×ˢ interior K := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    rcases (show x = 0 from hx) with rfl
    exact ha t ht
  obtain ⟨χ,hχ,_,h1,_,hs'⟩ := (hA.image hu).exists_contDiff_cutoff_eventuallyEq_one
    (isOpen_univ.prod isOpen_interior) hs
  let V := interior {z | χ z = 1}
  have hv : A ⊆ u ⁻¹' V := fun z hz ↦ mem_interior_iff_mem_nhds.mpr
    (h1 _ (mem_image_of_mem _ hz))
  obtain ⟨_,U,_,ho,hb',h0,hU⟩ := generalized_tube_lemma (isCompact_Icc (a := -b) (b := b))
    (isCompact_singleton (x := (0 : Vec d))) (isOpen_interior.preimage hu) hv
  obtain ⟨φ,hφ,_,h2,_,hφ'⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one ho h0
  refine ⟨c,e,φ,χ,he,?_,hφ,(h2 _ rfl).self_of_nhds,hχ,hs',fun z hz hz' ↦ ?_⟩
  · simpa [track] using h (-b) ⟨le_rfl,by linarith⟩
  have hy : u (z.1,offset b c e z) ∈ V := hU ⟨hb' hz,hφ' hz'⟩
  rw [show u (z.1,offset b c e z) = z by simp [u,offset]] at hy
  exact mem_interior_iff_mem_nhds.mp hy

end Beam

end RobustWave
