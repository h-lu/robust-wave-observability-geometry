module

public import Solution.Windows

/-! The sharp open endpoint in the time assertion of Corollary 2.3. -/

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
variable {U K : Set X}

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Static.shorter (h : Static B b U) (hB : Admissible B) (hU : RelOpen B.D U)
    (hb : 0 < b) : ∃ a ∈ Ioo 0 b, Static B a U := by
  obtain ⟨f,hf,hl,ho,hm,he⟩ := h
  have hK := hU.outside hB.2.1 Subset.rfl
  have hbb : -b ≤ b := by linarith
  have hh : ∀ᶠ a in 𝓝 b, ∀ x ∈ B.D \ U, f (-a,x) < 0 ∧ f (a,x) < 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hleft := left_mem_Icc.mpr hbb
    have hright := right_mem_Icc.mpr hbb
    have h1 := hf.regular (z := (-b,x)) ⟨hleft,hx.1⟩
    have h2 := hf.regular (z := (b,x)) ⟨hright,hx.1⟩
    have h3 : ContinuousAt (fun w : ℝ × X ↦ f (-w.1,w.2)) (b,x) :=
      h1.continuousAt.comp (x := (b,x)) (f := fun w : ℝ × X ↦ (-w.1,w.2)) (g := f)
        (continuousAt_fst.neg.prodMk_nhds continuousAt_snd)
    exact (h3.eventually (gt_mem_nhds (he (-b,x) ⟨hleft,hx⟩ (.inl rfl)))).and
      (h2.continuousAt.eventually (gt_mem_nhds (he (b,x) ⟨hright,hx⟩ (.inr rfl))))
  have ht : ∀ᶠ a in 𝓝[<] b, a < b := self_mem_nhdsWithin
  obtain ⟨a,hab,ha,ha'⟩ := (ht.and ((Eventually.and (lt_mem_nhds hb) hh).filter_mono
    nhdsWithin_le_nhds)).exists
  have hJ : J a ⊆ J b := Icc_subset_Icc (neg_le_neg hab.le) hab.le
  have hs : Smooth B a f := by
    obtain ⟨V,hv,hh,hv'⟩ := hf
    exact ⟨V,hv,(prod_mono_left hJ).trans hh,hv'⟩
  refine ⟨a,⟨ha,hab⟩,f,hs,fun z hz ↦ hl z ⟨hJ hz.1,hz.2⟩,
    fun z hz ↦ ho z ⟨hJ hz.1,hz.2⟩,fun z hz ↦ hm z ⟨hJ hz.1,hz.2⟩,?_⟩
  rintro ⟨t,x⟩ hz (ht | ht)
  · change t = -a at ht
    subst t
    exact (ha' x hz.2).1
  · change t = a at ht
    subst t
    exact (ha' x hz.2).2

theorem static_iff_beta_lt (hB : Admissible B) (hU : RelOpen B.D U)
    (hb : 0 < b) : Static B b U ↔ beta B U < ENNReal.ofReal b := by
  refine ⟨fun h ↦ ?_,static_of_beta_lt⟩
  obtain ⟨a,ha,hc⟩ := h.shorter hB hU hb
  exact (beta_le_of_static (r := a) (fun _ _ ht ↦ hc.longer hB hU ha.1.le ht.le)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hb).mpr ha.2)

theorem beta_finite_iff_exists (hB : Admissible B) (hU : RelOpen B.D U) :
    beta B U < ⊤ ↔ ∃ b : ℝ, 0 < b ∧ Static B b U := by
  refine ⟨exists_static_of_beta_finite,?_⟩
  rintro ⟨b,hb,hs⟩
  exact ((static_iff_beta_lt hB hU hb).mp hs).trans ENNReal.ofReal_lt_top

end RobustWave
