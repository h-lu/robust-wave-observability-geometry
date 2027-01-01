module

public import Solution.Cone

/-! Cover compact sets outside the nucleus by positive cone elements. Patch a second function across the compact region on which its signs are uncontrolled. -/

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
variable {A : Set (ℝ × X)} {z : ℝ × X} {f g : ℝ × X → ℝ}

theorem PairData.nucleus_closed [T2Space X] (D : PairData B b H E) :
    IsClosed (nucleus B b H E) := by
  have he : nucleus B b H E = H ∩
      ⋂ f ∈ {f | Cone B b H E f}, H ∩ f ⁻¹' {0} := by
    ext x
    simp only [nucleus,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage,mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h.1,fun f hf ↦ ⟨h.1,h.2 f hf⟩⟩,fun h ↦ ⟨h.1,fun f hf ↦ (h.2 f hf).2⟩⟩
  rw [he]
  refine D.compact.isClosed.inter (isClosed_biInter ?_)
  intro f hf
  exact ((show Cone B b H E f from hf).reg.continuousOn.mono D.inside).preimage_isClosed_of_isClosed
    D.compact.isClosed isClosed_singleton

variable [IsManifold (Iₑ d) ∞ X]

theorem PairData.cover (D : PairData B b H E) (hk : IsCompact A)
    (hs : A ⊆ H) (hd : Disjoint A (nucleus B b H E)) :
    ∃ f, Cone B b H E f ∧ ∀ z ∈ A, 0 < f z := by
  apply hk.induction_on (p := fun K ↦ ∃ f, Cone B b H E f ∧ ∀ z ∈ K, 0 < f z)
  · exact ⟨0,Cone.zero _ _ _ _,fun _ h ↦ h.elim⟩
  · rintro _ _ h ⟨f,hf,hp⟩
    exact ⟨f,hf,fun z hz ↦ hp z (h hz)⟩
  · rintro _ _ ⟨f,hf,hp⟩ ⟨g,hg,hq⟩
    refine ⟨_,hf.add hg D,?_⟩
    rintro z (hz|hz)
    · exact add_pos_of_pos_of_nonneg (hp z hz) (hg.nonneg z)
    · exact add_pos_of_nonneg_of_pos (hf.nonneg z) (hq z hz)
  · intro x hx
    have hn : ¬ ∀ f, Cone B b H E f → f x = 0 :=
      fun h ↦ disjoint_left.mp hd hx ⟨hs hx,h⟩
    obtain ⟨f,hf,hne⟩ := not_forall.mp hn |>.imp fun f h ↦ not_imp.mp h
    have hp := (hf.nonneg x).lt_of_ne (Ne.symm hne)
    have hr := hf.reg.regular (D.inside (hs hx))
    refine ⟨{z | 0 < f z},mem_nhdsWithin_of_mem_nhds ?_,f,hf,fun _ h ↦ h⟩
    exact hr.continuousAt.eventually (lt_mem_nhds hp)

theorem PairData.patch [T2Space X] (D : PairData B b H E)
    (hk : IsCompact A) (hs : A ⊆ H) (hd : Disjoint A (nucleus B b H E))
    (hg : Smooth B b g) (hn : ∀ z, 0 ≤ g z)
    (he : ∀ z ∈ H, z.1 = -b ∨ z.1 = b → g z = 0)
    (hl : ∀ z ∈ H, 0 < g z → z ∉ A → Lit B g z)
    (ho : ∀ z ∈ E, 0 < g z → z ∉ A → Inward B g z)
    (hp : 0 < g z) (hz : z ∈ nucleus B b H E) : False := by
  obtain ⟨f,hf,hpos⟩ := D.cover hk hs hd
  have h₁ := Lit.uniform D.body hk (hs.trans D.inside) hf.reg hg
    (fun x hx ↦ hf.light x (hs hx) (hpos x hx))
  have h₂ := Inward.uniform D.body (hk.inter_right D.wallCompact.isClosed)
    (inter_subset_right.trans (D.sub.trans D.inside)) (fun x hx ↦ D.wall x hx.2) hf.reg hg
    (fun x hx ↦ hf.inward x hx.2 (hpos x hx.1))
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h₃,h₄⟩ := (ht.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  have h : Cone B b H E (vary r f g) := by
    apply hf.combine D hg hn he hr
    · intro x hx h'
      by_cases ha : x ∈ A
      · exact .inr (h₃ x ha)
      · exact .inl (hl x hx h' ha)
    · intro x hx h'
      by_cases ha : x ∈ A
      · exact .inr (h₄ x ⟨ha,hx⟩)
      · exact .inl (ho x hx h' ha)
  exact (add_pos_of_nonneg_of_pos (hf.nonneg z) (mul_pos hr hp)).ne' (hz.2 _ h)

end RobustWave
