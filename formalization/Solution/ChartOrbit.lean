module

public import Solution.OrbitTails

/-! Uniform time translates, fixed spatial masks and compactly based chart estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Real
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {j : ℕ}
    {K : Set X} {b₀ M N t : ℝ} {χ : X → ℝ}


def delayed (t : ℝ) (a : ℝ × X → ℝ) := fun z : ℝ × X ↦ a (z.1-t,z.2)

def localNorm (p : X) (k : ℕ) (f : ℝ × X → ℝ) (z : ℝ × X) :=
  ‖iteratedFDeriv ℝ k (localField (d:=d+1) p f) (coord p z)‖

def SectionBound (p : X) (K : Set X) (b : ℝ) (k : ℕ) (f : ℝ × X → ℝ) (L : ℝ) :=
  ∀ z ∈ J b ×ˢ K, localNorm (d:=d) p k f z ≤ L

variable {A : X → H →L[ℝ] ℝ} {W : ℝ → ℝ → H} {F : ℝ → ℝ × X → ℝ} {e₀ : ℝ → ℝ}
omit [MeasurableSpace X] in
theorem OrbitBound.slice (hw : OrbitBound W M e₀)
    (ha : ContMDiff Iₘ 𝓘(ℝ,H →L[ℝ] ℝ) k A)
    (hχ : Nice χ) (he : ∀ N z, F N z = A z.2 (W N z.1))
    (hc : IsCompact K) (hs : K ⊆ (cₚ).source) (hb : b₀+b₀ ≤ M) :
    ∀ᶠ N : ℝ in atTop, ∀ t ∈ J b₀,
      SectionBound (d:=d) p K b₀ k (fixed χ * delayed t (F N)) (N^(k+6)*e₀ N) := by
  let E := (J b₀) ×ˢ ((cₚ) '' K)
  let O : Set (Site (d+1)) := Prod.snd ⁻¹' (cₚ).target
  let G := fun z : Site (d+1) ↦ χ ((cₚ).symm z.2) • A ((cₚ).symm z.2)
  have hE : IsCompact E := isCompact_Icc.prod (hc.image_of_continuousOn
    ((cₚ).continuousOn.mono hs))
  have hO : IsOpen O := (cₚ).open_target.preimage continuous_snd
  have hi : E ⊆ O := by
    rintro ⟨t,x⟩ ⟨_,q,hq,rfl⟩
    exact (cₚ).map_source (hs hq)
  have hG (z : Site (d+1)) (hz : z ∈ O) : ContDiffAt ℝ k G z := by
    have hr := (ha _).comp z.2 ((chart_inv_smooth (p:=p) (y:=z.2) hz).of_le (by simp))
    have h₁ : ContDiffAt ℝ k (view p χ) z.2 := (view_smooth hz hχ).of_le (by simp)
    exact (h₁.smul hr.contDiffAt).comp z contDiffAt_snd
  filter_upwards [hw.eval hE hO hi hG] with N hn t ht z hz
  have hz' : coord p z ∈ E := ⟨hz.1,mem_image_of_mem _ hz.2⟩
  have hb' : |z.1-t| ≤ M := abs_le.mpr ⟨by linarith [hz.1.1,ht.2],by linarith [hz.1.2,ht.1]⟩
  have hh : localField (d:=d+1) p (fixed χ * delayed t (F N)) =
      fun z : Site (d+1) ↦ G z (W N (z.1-t)) := by
    ext1
    simp only [localField,Pi.mul_apply,fixed,delayed,he,G,smul_apply,smul_eq_mul]
  rw [localNorm,hh]
  exact hn _ hz' t hb'

end Recovery

end RobustWave
