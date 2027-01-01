module

public import Solution.Background
public import Solution.Nucleus
public import Solution.Exclusion

/-! Proposition 2.2, the full alternative between the frozen certificate and a closed middle witness. -/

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

theorem PairData.certificate_of_no_middle (D : PairData B b H E)
    (hm : ¬ ∃ z ∈ nucleus B b H E, z.1 = 0) : Certificate B b H E := by
  let K := H ∩ {z | z.1 = 0}
  have hk : IsCompact K := D.compact.inter_right (isClosed_eq continuous_fst continuous_const)
  have hdis : Disjoint K (nucleus B b H E) :=
    disjoint_left.mpr fun x hx h ↦ hm ⟨x,h,hx.2⟩
  obtain ⟨f,hf,hpos⟩ := D.cover hk inter_subset_left hdis
  obtain ⟨g,hg,hl,ho,hn⟩ := D.background
  have hsmall : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ K, 0 < vary r f g x := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have h := D.inside hx.1
    have h1 := (hf.reg.regular h).continuousAt.comp (x := ((0:ℝ),x)) continuousAt_snd
    have h2 := (hg.regular h).continuousAt.comp (x := ((0:ℝ),x)) continuousAt_snd
    have h0 : 0 < f x + 0 * g x := by simpa using hpos x hx
    exact (h1.add (continuousAt_fst.mul h2)).eventually (lt_mem_nhds h0)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (hp.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,hf.reg.vary hg r,?_,?_,fun x hx he ↦ hr' x ⟨hx,he⟩,?_⟩
  · intro x hx
    apply (lit_iff _ _ _).mp
    intro v hv
    have h1 := hf.hess_nonneg D hx hv
    have h2 := hl x hx v hv
    exact (add_pos_of_nonneg_of_pos h1 (mul_pos hr h2)).trans_eq
      (vary_hess B x.2 ((hf.reg.preferred (D.inside hx)).of_le (by simp))
        ((hg.preferred (D.inside hx)).of_le (by simp)) r (1,v) (1,v)).symm
  · intro x hx
    apply (inward_iff _ _ _).mpr
    intro ρ hρ
    have h := D.inside (D.sub hx)
    rw [normalValue_vary B ρ ((hf.reg.preferred h).of_le (by simp)) ((hg.preferred h).of_le (by simp))]
    exact add_neg_of_nonpos_of_neg (hf.normal_nonpos hx hρ) (mul_neg_of_pos_of_neg hr (ho x hx ρ hρ))
  · intro x hx he
    rw [vary,hf.faces x hx he,zero_add]
    exact mul_neg_of_pos_of_neg hr (hn x hx)

theorem PairData.failure_iff (D : PairData B b H E) :
    ¬ Certificate B b H E ↔ ∃ F, Witness B b H E F := by
  constructor
  · intro h
    have hmid : ∃ z ∈ nucleus B b H E, z.1 = 0 := by
      by_contra hn
      exact h (D.certificate_of_no_middle hn)
    exact ⟨_,D.nucleus_witness hmid⟩
  · rintro ⟨F,hF⟩ hc
    exact hc.no_witness D.body D.inside D.wallCompact.isClosed D.wall hF

theorem PairData.certificate_iff (D : PairData B b H E) :
    Certificate B b H E ↔ ¬ ∃ F, Witness B b H E F := by
  rw [← D.failure_iff,not_not]

theorem PairData.alternative (D : PairData B b H E) :
    Xor (Certificate B b H E) (∃ F, Witness B b H E F) := by
  exact xor_iff_iff_not.mpr D.certificate_iff

end RobustWave
