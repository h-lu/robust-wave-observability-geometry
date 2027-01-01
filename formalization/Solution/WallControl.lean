module

public import Solution.CutInverse
public import Solution.ObservationZero

/-! Choice of the local cutoff. A nonzero wall coefficient is allowed only on a measured normal window. -/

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

structure WallControl (C : Contact B b E₀ F z) (G₀ : Set (ℝ × X)) (χ : SmoothBumpFunction (Iₛ d) z) where
  supp : tsupport χ ⊆ C.O
  R : ℝ
  nonneg : 0 ≤ R
  bound : ∀ x ∈ tsupport χ, x.2 ∈ frontier B.D → traceD B C.φ x ≤ R
  measured : R ≠ 0 → ∀ x ∈ tsupport χ, x.2 ∈ frontier B.D → x ∈ G₀
  empty : G₀ = ∅ → R = 0

omit [BorelSpace X] [SecondCountableTopology X] in
theorem wallControl (hB : Admissible B) (C : Contact B b E₀ F z)
    (hg : RelOpen (wallBase B b) G₀)
    (hz : z.2 ∈ frontier B.D → z ∈ E₀ ∨ z ∈ G₀) :
    ∃ χ, Nonempty (WallControl C G₀ χ) := by
  by_cases h : z ∈ G₀
  · obtain ⟨U,hU,he⟩ := hg
    obtain ⟨χ,hχ⟩ := bump_at (d := d) (z := z) (P := fun x ↦ x ∈ C.O ∩ U)
      ((C.openSet.inter hU).mem_nhds ⟨C.mem,(he ▸ h : z ∈ wallBase B b ∩ U).2⟩)
    obtain ⟨R,hR⟩ := (isCompact_Icc.prod hB.wall_compact).exists_bound_of_continuousOn
      (hB.traceD_continuous C.pos.reg b)
    refine ⟨χ,⟨(fun {x} hx ↦ (hχ x hx).1),|R|,abs_nonneg _,?_,?_,?_⟩⟩
    · intro x hx hw
      have hh := hR x ⟨Ioo_subset_Icc_self (C.time x (hχ x hx).1),hw⟩
      rw [Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans (hh.trans (le_abs_self _))
    · intro _ x hx hw
      rw [he]
      exact ⟨⟨C.time x (hχ x hx).1,hw⟩,(hχ x hx).2⟩
    exact fun h0 ↦ (show False by simp [h0] at h).elim
  have hs : ∀ᶠ x in 𝓝 z, x.2 ∈ frontier B.D → traceD B C.φ x ≤ 0 := by
    by_cases hw : z.2 ∈ frontier B.D
    · filter_upwards [C.openSet.mem_nhds C.mem] with x hx
      exact fun hxw ↦ (C.sign ((hz hw).resolve_right h) x hx hxw).le
    filter_upwards [continuous_snd.continuousAt.eventually
      (isClosed_frontier.isOpen_compl.eventually_mem hw)] with x hx
    exact fun he ↦ (hx he).elim
  obtain ⟨χ,hχ⟩ := bump_at (d := d) (z := z)
    ((C.openSet.eventually_mem C.mem).and hs)
  exact ⟨χ,⟨fun {x} hx ↦ (hχ x hx).1,0,le_rfl,fun x hx ↦ (hχ x hx).2,
    fun hn ↦ (hn rfl).elim,fun _ ↦ rfl⟩⟩

def wallMass (B : Body d X) (b : ℝ) (G₀ : Set (ℝ × X)) (a : ℝ × X → ℝ) :=
  ∫ x in G₀, traceD B a x^2 ∂slab B.area b

theorem trace_sq_int (hB : Admissible B) (b : ℝ) (ha : Reg d a) :
    Integrable (fun x ↦ traceD B a x^2) (slab B.area b) := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  exact slab_integrable hB.wall_compact hB.area_ae ((hB.traceD_continuous ha b).pow 2)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem wallMass_nonneg (B : Body d X) (b : ℝ) (G₀ : Set (ℝ × X)) (a : ℝ × X → ℝ) :
    0 ≤ wallMass B b G₀ a := integral_nonneg fun _ ↦ sq_nonneg _
end Lorentz

end RobustWave
