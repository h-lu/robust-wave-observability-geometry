module

public import Solution.TrialErrors
public import Solution.GlobalError

/-! L² bounds on the deviation of measurements from a specified comparison field using the spatial Hilbert-space error at each time. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b
open Traj
variable {Y' : ℝ → H₀ hB n} {P' F' R : ℝ → Lp (Vec n) 2 B.vol}
    {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

section
variable {Ω E₀ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E₀]
    {m : Measure Ω} {A₀ : Set Ω} {u₀ v₀ : Ω → E₀}

theorem measured_error (hu : MemLp u₀ 2 m) (hv : MemLp v₀ 2 m) :
    l2 (m.restrict A₀) u₀ ≤ l2 m (u₀-v₀) + l2 (m.restrict A₀) v₀ := by
  have h := l2_triangle ((hu.sub hv).restrict A₀) (hv.restrict A₀)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (l2_mono Measure.restrict_le_self (hu.sub hv)) le_rfl)

theorem PathL2.sub {w q : ℝ × Ω → E₀} (h : PathL2 m b w) (h' : PathL2 m b q) :
    PathL2 m b (w-q) := by
  obtain ⟨hw,U,hU,hu⟩ := h
  obtain ⟨hq,V,hV,hv⟩ := h'
  exact ⟨hw.sub hq,U-V,hU.sub hV,fun t ht ↦
    ((hu t ht).sub (hv t ht)).trans (Lp.coeFn_sub _ _).symm⟩
end

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [SecondCountableTopology X]
    [BorelSpace X]
theorem PathL2.slab_bound {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    {u : ℝ × X → E₀} {D : ℝ} (h : PathL2 B.vol b u)
    (hB : VolumeFacts B) (hb : -b ≤ b) (hD : 0 ≤ D)
    (ha : ∀ t ∈ J b, l2 B.vol (fun x ↦ u (t,x)) ≤ D) : l2 μ u ≤ D * rootDuration b := by
  obtain ⟨hf,he⟩ := h.local_average hB (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb)
  rw [hB.local_slab (left_mem_Icc.mpr hb)
    (right_mem_Icc.mpr hb)] at he
  have h₁ : rootDuration b ^ 2 = volume.real (J b) := by
    rw [rootDuration,l2_sq (memLp_time continuous_const _)]
    simp [timeVol]
  apply le_of_sq_le_sq _ (mul_nonneg hD (rootDuration_nonneg _))
  rw [mul_pow,h₁,mul_comm]
  exact Lorentz.global_error hf he (fun _ _ ↦ l2_nonneg _ _) ha

theorem PathL2.region_bound {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    {u v : ℝ × X → E₀} {D : ℝ} {H₁ K : ℝ → Lp E₀ 2 B.vol}
    (h : PathL2 B.vol b u) (h' : PathL2 B.vol b v)
    (hB : VolumeFacts B) (hb : -b ≤ b) (hD : 0 ≤ D)
    (hu : ∀ t ∈ J b, (fun x ↦ u (t,x)) =ᵐ[B.vol] H₁ t)
    (hv : ∀ t ∈ J b, (fun x ↦ v (t,x)) =ᵐ[B.vol] K t)
    (ha : ∀ t ∈ J b, dist (H₁ t) (K t) ≤ D) :
    l2 ((μ).restrict W₀) u ≤ D * rootDuration b + l2 ((μ).restrict W₀) v := by
  refine (measured_error h.1 h'.1).trans (add_le_add
    ((h.sub h').slab_bound hB hb hD ?_) le_rfl)
  exact fun t ht ↦ (l2_dist (hu t ht) (hv t ht)).trans_le (ha t ht)

end RobustWave
