module

public import Solution.Cutoff
public import Solution.Violation

/-! The common zero set always satisfies the witness maximum test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

/-- Choose a strictly positive level on the annulus, including the case
that the annulus contains no point of the common zero set. -/
theorem compact_negative_level {A : Type*} [TopologicalSpace A] {K : Set A}
    {S : A → ℝ} (hk : IsCompact K) (hc : ∀ x ∈ K, ContinuousAt S x)
    (hn : ∀ x ∈ K, S x < 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ K, S x < -α := by
  have hh : ∀ᶠ α in 𝓝 (0:ℝ), ∀ x ∈ K, S x < -α := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hu : ContinuousAt (fun w : ℝ × A ↦ S w.2 + w.1) (0,x) :=
      ((hc x hx).comp (x := ((0:ℝ),x)) continuousAt_snd).add continuousAt_fst
    have h0 : S x + 0 < 0 := by simpa using hn x hx
    exact (hu.eventually (gt_mem_nhds h0)).mono fun _ h ↦ lt_neg_iff_add_neg.mpr h
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (ht.and (hh.filter_mono nhdsWithin_le_nhds)).exists

theorem PairData.nucleus_test (D : PairData B b H E)
    (hz : z ∈ nucleus B b H E) (ht : z.1 ∈ Ioo (-b) b)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z))
    (hm : IsLocalMaxOn f (nucleus B b H E) z) (ho : z ∈ E → Inward B f z) :
    TangentTest B f z := by
  by_contra hn
  obtain ⟨S,hzero,_,hs⟩ := D.violation ht hf hm ho hn
  obtain ⟨χ,hχ⟩ := bump_at (d := d) hs
  obtain ⟨V,hV,hoV,hzV⟩ := mem_nhds_iff.mp χ.eventuallyEq_one
  let K := (H ∩ tsupport χ) \ V
  have hk : IsCompact K := (D.compact.inter_right (isClosed_tsupport χ)).diff hoV
  have hc (x : ℝ × X) (hx : x ∈ tsupport χ) : ContinuousAt S x := (hχ x hx).1.continuousAt
  obtain ⟨α,hα,hneg⟩ := compact_negative_level (hk.inter_right D.nucleus_closed)
    (fun x hx ↦ hc x hx.1.1.2) (fun x hx ↦
      (hχ x hx.1.1.2).2.2.2.2 hx.2 (fun h ↦ hx.1.2 (h.symm ▸ hzV)))
  let A := K ∩ S ⁻¹' Ici (-α)
  have hA : IsCompact A := by
    have hh : ContinuousOn S K := fun x hx ↦ (hc x hx.1.2).continuousWithinAt
    exact hk.of_isClosed_subset (hh.preimage_isClosed_of_isClosed hk.isClosed isClosed_Ici)
      inter_subset_left
  have hdis : Disjoint A (nucleus B b H E) :=
    disjoint_left.mpr fun x hx h ↦ (hneg x ⟨hx.1,h⟩).not_ge hx.2
  let g := fun x ↦ χ x * profile α (S x)
  have hg : Smooth B b g :=
    smooth_of_global B b (bump_cut (f := profile α ∘ S) χ
      (fun x hx ↦ profile_local (hχ x hx).1 α))
  have hnonneg (x : ℝ × X) : 0 ≤ g x := mul_nonneg χ.nonneg (profile_nonneg _ _)
  have he (x : ℝ × X) (_ : x ∈ H) (ht' : x.1 = -b ∨ x.1 = b) : g x = 0 := by
    by_cases h : χ x = 0
    · simp [g,h]
    have hh := (hχ x (bump_support h)).2.1
    exact False.elim (ht'.elim hh.1.ne' hh.2.ne)
  have hgood (x : ℝ × X) (hx : x ∈ H) (hp : 0 < g x) (ha : x ∉ A) :
      Lit B g x ∧ (x ∈ E → Inward B g x) := by
    have hxs := bump_support (χ := χ) (x := x) (fun h ↦ hp.ne' (by simp [g,h]))
    have hs' : 0 < profile α (S x) := pos_of_mul_pos_right hp χ.nonneg
    have hxV : x ∈ V := by
      by_contra h
      exact ha ⟨⟨⟨hx,hxs⟩,h⟩,(profile_pos.mp hs').le⟩
    have heq : profile α ∘ S =ᶠ[𝓝 x] g := by
      filter_upwards [hoV.mem_nhds hxV] with w hw
      have he' : χ w = 1 := hV hw
      simp [g,he']
    obtain ⟨hS,_,hL,hN,_⟩ := hχ x hxs
    have hr : ContDiffAt ℝ 2 (localField x.2 S) (coord (d := d) x.2 x) := by
      refine (local_regular (mem_chart_target _ _) ?_).of_le (by simp)
      simpa [decode,coord] using hS
    have hφ := (profile_smooth α).contDiffAt (x := S x)
    exact ⟨(hL.post hr (hφ.of_le (by simp)) (profile_deriv_pos hs')
      (profile_convex hs')).congr heq, fun h ↦
        ((hN h).post hr (hφ.of_le (by simp)) (profile_deriv_pos hs')).congr heq⟩
  have hg0 : 0 < g z := by
    rw [show g z = profile α 0 by simp [g,hzero]]
    exact profile_pos.mpr (neg_lt_zero.mpr hα)
  exact D.patch hA (fun _ h ↦ h.1.1.1) hdis hg hnonneg he
    (fun x hx hp ha ↦ (hgood x hx hp ha).1)
    (fun x hx hp ha ↦ (hgood x (D.sub hx) hp ha).2 hx) hg0 hz

theorem PairData.nucleus_witness (D : PairData B b H E)
    (hm : ∃ z ∈ nucleus B b H E, z.1 = 0) : Witness B b H E (nucleus B b H E) :=
  ⟨D.nucleus_closed,fun _ h ↦ h.1,hm,fun _ hz ht _ hf hmax _ ho ↦
    D.nucleus_test hz ht hf hmax ho⟩

end RobustWave
