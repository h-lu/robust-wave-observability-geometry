module

public import Solution.LaunchMatches

/-! Matched measurements after the spatial cutoff and normalization by the central weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan.Launch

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
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
variable {D : Modes hB 1} {M T N α : ℝ} {j : ℕ}
variable (Z : Launch D Y M T P₀ j)
local notation "A₀" => Z.L.guide
local notation "E₀" => Z.entry
local notation "C₀" => chartAt (Vec (d+1)) Z.L.guide.p
variable {Z} (h : Z.Issued (α:=α) p₀) {q₀ : ℝ × X}


include h
theorem Issued.multiplier (hu : q₀.2 ∈ (E₀).U) :
    ∃ c, |c| ≤ p₀.μ^5 ∧ (length p₀)⁻¹^2 = c * P₀.ratio p₀ (E₀).a q₀ := by
  apply h.rung.budget
  exact ((E₀).close _ (fun he ↦ one_ne_zero (((E₀).home _ hu).eq_of_nhds.symm.trans
    he.eq_of_nhds : (1:ℝ)=0))).2

theorem Issued.all_eq (hz : P₀.Includes Z.L q₀) (ht : t ∈ J P₀.b)
    (hu : q₀.2 ∈ (E₀).U) (i : Fin (E₀).k) :
    ∃ c : ℝ, |c| ≤ p₀.μ^5 ∧
      allJet D Y (A₀) p₀.N (q₀.1-t) (length p₀) ((C₀) q₀.2) ((E₀).Z i) =
        c • (h.note i ht).all Z.L q₀ := by
  obtain ⟨c,hc,he⟩ := h.multiplier hu
  refine ⟨c,hc,?_⟩
  have hf : Static (A₀).U.full (A₀).allDirs := basis_static (A₀).U _
  rw [Note.all,Measurement.Frame.param]
  change _ = (A₀).U.full.sample _ (c * P₀.ratio p₀ (E₀).a q₀)
    (localField (A₀).p (fixed r * cutSpace (E₀).χ (((E₀).Z i).part Y P₀.factor p₀.N) t))
    (q₀.1,(C₀) q₀.2)
  rw [mul_field,←he,hf.cut_sample ((E₀).home _ hu) (Z.L.valid hz.2.1).1]
  rfl

theorem Issued.face_eq (hz : P₀.Includes Z.L q₀) (ht : t ∈ J P₀.b)
    (hu : q₀.2 ∈ (E₀).U) (i : Fin (E₀).k) :
    ∃ c : ℝ, |c| ≤ p₀.μ^5 ∧
      faceJet D Y (A₀) p₀.N (q₀.1-t) (length p₀) ((C₀) q₀.2) ((E₀).Z i) =
        c • (h.note i ht).face Z.L q₀ := by
  obtain ⟨c,hc,he⟩ := h.multiplier hu
  refine ⟨c,hc,?_⟩
  have hf : Static (A₀).U.face (cross (A₀).U) := basis_static (A₀).U (A₀).U.axis.axes
  rw [Note.face,Measurement.Frame.param]
  change _ = (A₀).U.face.sample _ (c * P₀.ratio p₀ (E₀).a q₀)
    (localField (A₀).p (cutSpace (E₀).χ (((E₀).Z i).part Y P₀.factor p₀.N) t))
    (q₀.1,(C₀) q₀.2)
  rw [←he,hf.cut_sample ((E₀).home _ hu) (Z.L.valid hz.2.1).1]
  rfl

end Recovery.Compass.Plan.Launch

end RobustWave
