module

public import Solution.LocalStep
public import Solution.Margin

/-! A geometric certificate reaches a whole time interval, with uniform constants and a residual, for every smooth Dirichlet field. Stationary cylinders include both time faces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

variable {hB : Admissible B} {M : ℝ} {en : Bool} {W₀ : Set (ℝ × X)}
  {f₀ : Traj hB n}

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem static_moving {U : Set X} (h : Static B b U) : Moving B b (J b ×ˢ U) ∅ := by
  have he : (J b ×ˢ B.D) \ (J b ×ˢ U) = J b ×ˢ (B.D \ U) := by
    ext x
    simp only [Set.mem_sdiff,mem_prod]
    tauto
  have hh : J b ×ˢ (B.D \ U) ∩ J b ×ˢ frontier B.D = J b ×ˢ ((B.D \ U) ∩ frontier B.D) := by
    ext x
    simp only [mem_prod,mem_inter_iff]
    tauto
  simpa only [Static,Moving,he,sdiff_empty,hh] using h

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem cylinder_open {U : Set X} (h : RelOpen B.D U) :
    RelOpen (J b ×ˢ B.D) (J b ×ˢ U) := by
  obtain ⟨V,hV,rfl⟩ := h
  exact ⟨Prod.snd ⁻¹' V,hV.preimage continuous_snd,by ext; simp; tauto⟩

omit [IsManifold (Iₑ d) ∞ X] [BorelSpace X] [SecondCountableTopology X] [T2Space X] in
theorem slab_pair (hB : Admissible B) (hw : RelOpen (J b ×ˢ B.D) W₀)
    (hg : RelOpen (wallBase B b) G₀) :
    PairData B b ((J b ×ˢ B.D) \ W₀)
      ((((J b ×ˢ B.D) \ W₀) ∩ (J b ×ˢ frontier B.D)) \ G₀) := by
  have hc := hw.outside (isCompact_Icc.prod hB.2.1) Subset.rfl
  exact ⟨hB,hc,sdiff_subset,(wall_open_closed hg).outside
    (hc.inter_right (isClosed_Icc.prod isClosed_frontier)) inter_subset_right,
    sdiff_subset.trans inter_subset_left,fun _ h ↦ h.1.2.2⟩

theorem outside_reached (hB : Admissible B) (hw : RelOpen (J b ×ˢ B.D) W₀)
    (en : Bool) (G₀ : Set (ℝ × X)) :
    (readings hB b en W₀ G₀).reachedᶜ ⊆ (J b ×ˢ B.D) \ W₀ := by
  let H := (J b ×ˢ B.D) \ W₀
  have hc : IsCompact H := hw.outside (isCompact_Icc.prod hB.2.1) Subset.rfl
  have h : (readings hB b en W₀ G₀).Good Hᶜ := by
    apply Propagation.Readings.good_of_obs
    rintro M ⟨n,f⟩
    have hs : Hᶜ ≤ᵐ[slab B.vol b] W₀ := by
      filter_upwards [slab_mem hB b] with x hx
      exact fun he ↦ Classical.byContradiction fun hn ↦ he ⟨hx,hn⟩
    have he : mass B b en f.field Hᶜ ≤ mass B b en f.field W₀ :=
      setIntegral_mono_set (hB.slab_int _ (bulk_cont hB en f.reg)).integrableOn
        (.of_forall (bulk_pos _ _ _)) hs
    exact he.trans ((le_add_of_nonneg_right (normalMass_pos B b G₀ f.field)).trans
      (le_add_of_nonneg_right (error_pos B b M f.field)))
  exact fun x hx ↦ Classical.byContradiction fun hn ↦
    hx (h.subset_reached hc.isClosed.isOpen_compl hn)

theorem reach_middle (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (J b ×ˢ B.D) W₀) (hg : RelOpen (wallBase B b) G₀)
    (h : Moving B b W₀ G₀) (hen : en = false → G₀ = ∅) :
    ∃ r ∈ Ioo 0 b, (readings hB b en W₀ G₀).Good (Icc 0 r ×ˢ B.D) := by
  let D := readings hB b en W₀ G₀
  have hh := outside_reached hB hw en G₀
  refine D.middle (slab_pair hB hw hg) hb h hh ?_
  intro z hz C
  obtain ⟨χ,⟨R⟩⟩ := wallControl hB C hg (by
    intro hwall
    by_cases h' : z ∈ G₀
    · exact .inr h'
    exact .inl ⟨⟨hh hz,(hh hz).1.1,hwall⟩,h'⟩)
  obtain ⟨P⟩ := edgeWeight C χ R.supp D.reached_open.isClosed_compl
  have hg' := D.compact P.compact (show P.A ⊆ D.reached by simpa [D] using P.sub)
  have hs := P.step R hB (by linarith) (wall_measurable hg) W₀ hen
  exact ⟨P.target,P.target_open.mem_nhds P.target_mem,hs.apply hg'⟩

theorem smooth_reach (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (J b ×ˢ B.D) W₀) (hg : RelOpen (wallBase B b) G₀)
    (h : Moving B b W₀ G₀) (hen : en = false → G₀ = ∅) :
    ∃ r ∈ Ioo 0 b, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → ∀ M : ℝ, 0 ≤ M →
      M^2 ≤ t^3 → ∀ n : ℕ, ∀ f : Traj hB n,
      mass B b en f.field (Icc 0 r ×ˢ B.D) ≤ Real.exp (K*t)*cost B b en W₀ G₀ M f.field +
        Real.exp (-t)*mass B b en f.field univ := by
  obtain ⟨r,hr,K,hK,hh⟩ := reach_middle hB hb hw hg h hen
  exact ⟨r,hr,K,hK,fun t ht M hm hM n f ↦ hh t ht M hm hM ⟨n,f⟩⟩
end Lorentz

end RobustWave
