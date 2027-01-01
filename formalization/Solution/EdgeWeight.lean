module

public import Solution.SupportWeight
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Separate the cutoff derivatives from the contact. A second smooth weight is constant and negative off a compact subset of the reached region. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

def core {z : ℝ × X} (χ : SmoothBumpFunction (Iₛ d) z) :=
  interior {x | χ x = 1}

def edge {z : ℝ × X} (χ : SmoothBumpFunction (Iₛ d) z) :=
  tsupport χ \ core χ

omit [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X] [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem center_core (χ : SmoothBumpFunction (Iₛ d) z) : z ∈ core χ :=
  mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one

omit [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem core_one {χ : SmoothBumpFunction (Iₛ d) z} {x : ℝ × X}
    (h : x ∈ core χ) : ⇑χ =ᶠ[𝓝 x] 1 :=
  mem_interior_iff_mem_nhds.mp h

omit [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem edge_compact (χ : SmoothBumpFunction (Iₛ d) z) : IsCompact (edge χ) :=
  χ.hasCompactSupport.isCompact.diff isOpen_interior

structure EdgeWeight (C : Contact B b E₀ F z) (χ : SmoothBumpFunction (Iₛ d) z) where
  θ : ℝ × X → ℝ
  reg : ContMDiff (Iₛ d) Iᵣ ∞ θ
  δ : ℝ
  pos : 0 < δ
  A : Set (ℝ × X)
  compact : IsCompact A
  sub : A ⊆ Fᶜ
  low : ∀ x ∉ A, θ x = -δ
  high : ∀ x ∈ edge χ, C.φ x ≤ θ x

omit [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem edge_gap (C : Contact B b E₀ F z) (χ : SmoothBumpFunction (Iₛ d) z)
    (hχ : tsupport χ ⊆ C.O) (hF : IsClosed F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ edge χ ∩ F, C.φ x < -δ := by
  have h (x) (hx : x ∈ edge χ ∩ F) : C.φ x < 0 :=
    C.gap x (hχ hx.1.1) hx.2 (fun e ↦ hx.1.2 (e.symm ▸ center_core χ))
  by_cases hn : (edge χ ∩ F).Nonempty
  · obtain ⟨x,hx,hm⟩ := ((edge_compact χ).inter_right hF).exists_isMaxOn hn
      C.pos.reg.continuous.continuousOn
    exact ⟨-C.φ x/2,by linarith [h x hx],fun y hy ↦
      (hm hy).trans_lt (by linarith [h x hx])⟩
  exact ⟨1,one_pos,fun x hx ↦ (hn ⟨x,hx⟩).elim⟩

omit [BorelSpace X] in
theorem edgeWeight (C : Contact B b E₀ F z) (χ : SmoothBumpFunction (Iₛ d) z)
    (hχ : tsupport χ ⊆ C.O) (hF : IsClosed F) :
    Nonempty (EdgeWeight C χ) := by
  obtain ⟨δ,hδ,hg⟩ := edge_gap C χ hχ hF
  let K := edge χ ∩ {x | -δ ≤ C.φ x}
  have hk : IsCompact K := (edge_compact χ).inter_right (isClosed_le continuous_const C.pos.reg.continuous)
  have hd : K ⊆ Fᶜ := fun x hx h ↦ hx.2.not_gt (hg x ⟨hx.1,h⟩)
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨A,hA,hkA,hAF⟩ := exists_compact_between hk hF.isOpen_compl hd
  obtain ⟨u,hu,hu',hub⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (Iₛ d)
    (n := ⊤) hk.isClosed hkA
  obtain ⟨L,hL⟩ := (edge_compact χ).exists_bound_of_continuousOn C.pos.reg.continuous.continuousOn
  let θ := fun x ↦ -δ + (|L|+δ) * u x
  have hr : Reg d θ := contMDiff_const.add (contMDiff_const.mul u.contMDiff)
  refine ⟨θ,hr,δ,hδ,A,hA,hAF,fun x hx ↦ by simp [θ,hu' x hx],?_⟩
  intro x hx
  by_cases hl : -δ ≤ C.φ x
  · have he := hu.self_of_nhdsSet x ⟨hx,hl⟩
    have hb : C.φ x ≤ L := (le_abs_self _).trans (by simpa using hL x hx)
    dsimp [θ]
    rw [he,mul_one]
    linarith [le_abs_self L]
  exact (le_of_not_ge hl).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hub x).1))
end Lorentz

end RobustWave
