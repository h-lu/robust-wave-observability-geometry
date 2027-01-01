module

public import Solution.ChartNormal

/-! A successful measured jet rules out simultaneous collapse of the physical generators. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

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
open Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]
open Measurement Waves
variable {n j m : ℕ} {M : Mode (d+1) n} {D₀ : P₀.Collection p₀}
  {A : Compass B r} {v₀ : ℕ → ℝ}
local notation "cₐ" => chartAt (Vec (d+1)) A.p
local notation "cₗ" => chartAt (Vec (d+1)) L.guide.p
variable {D : ∀ i, P₀.Collection (p₁ i)} {v₁ : ι → ℕ → ℝ}
  {Y : ι → ℝ × X} {H : ι → Site n} {T : ι → Site (d+1)}
  {α : ι → ℕ}


open Scene.Panel
variable {H₁ V₁ : Family ι X}

theorem generators (hB : Admissible B) (hz : Z.limit.2 ∈ L.K)
    (hm : ∀ᶠ i in R₁.l, (Z.atPt i).2 ∈ L.K) (hw : Jets Z 1 false F)
    (hc : Collapsed B Z F) :
    let T := Z.chart (L.valid hz).1
    let D := inChart (d:=d+1) L.guide.p F
    Grade W 1 true (T.get D) ∧
    Grade W 2 true (T.get fun k ↦ L.guide.U.full.square (D k)) ∧
    Grade W 3 true (T.get fun k ↦ L.guide.U.full.mix (D k) (L.guide.U.full.square (D k))) ∧
    Grade W 4 true (T.get fun k ↦ L.guide.U.full.square (L.guide.U.full.square (D k))) := by
  have he := (hm.and hw.reg).mono fun i hi ↦
    L.guide.U.identities hB hi.2 (L.valid hi.1).1 (aligned hi.1)
  exact ⟨hc.value.congr (he.mono fun _ h ↦ h.1.symm),
    hc.square.congr (he.mono fun _ h ↦ h.2.1.symm),
    hc.mixed.congr (he.mono fun _ h ↦ h.2.2.1.symm),
    hc.last.congr (he.mono fun _ h ↦ h.2.2.2.symm)⟩

theorem normal_small (hB : Admissible B) (hm : ∀ᶠ i in R₁.l, (Z.atPt i).2 ∈ L.K)
    (he : ∀ᶠ j in R₁.l, r (Z.atPt j).2 = 0)
    (hw : ApproxField B (fixed r) Z false V₁ F) (hc : Collapsed B Z F) :
    Grade W 1 true (fun i ↦ Measurement.diff L.guide.U.normal (localField L.guide.p (F i))
      (coordinates L (Z.atPt i))) := by
  have hr := (Jets.fixed Z (Local.of_reg L.guide.factor.fixed_reg)).wave hB
  apply (((hc.value.mul hr.value).sub hw.defect.value).smul (1/2)).congr
  filter_upwards [hm,he,hw.field.reg] with i hi hr hf
  exact (normal (v:=V₁ i) hi hr hf).symm

theorem recover (hB : Admissible B) (ht : Thin R₁) (hz : Z.limit.2 ∈ L.K)
    (hm : ∀ᶠ i in R₁.l, (Z.atPt i).2 ∈ L.K)
    (hv : Z.get H₁ =ᶠ[R₁.l] W.val)
    (he : ∀ᶠ i in R₁.l, M.flag → r (Z.atPt i).2 = 0)
    (hw : ApproxField B (fixed r) Z false V₁ F)
    (hu : UnitAt W 0 (fun i ↦ (reading (measure L M (p₁ i) (H₁ i (Z.atPt i))⁻¹
      (F i) (Z.atPt i))).size)) :
    UnitAt W 0 (Z.get fun i ↦ size B (F i) (H₁ i)) := by
  have h' : UnitAt W 0 (observes L.guide.p (frame L.guide M) Z (length ∘ p₁)
      (fun i ↦ M.field r (F i))) := by
    constructor
    · filter_upwards [hu.1,hv] with i hi h
      change H₁ i (Z.atPt i) = W.val i at h
      rw [h] at hi
      exact hi
    apply hu.2.congr
    filter_upwards [hv] with i h
    change H₁ i (Z.atPt i) = W.val i at h
    simp only [normalized_zero,Pi.inv_apply,h]; rfl
  clear hu
  by_contra h
  have hc := collapsed ht hv h
  have hl := length_rate R₁ p₁
  cases M
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := generators hB hz hm hw.field hc
    have hj := hw.field.chart (L.valid hz).1
    have hn := normal_small hB hm (he.mono fun _ hi ↦ hi rfl) hw hc
    exact (L.guide.U.loss hj h₁ h₂ h₃ h₄ hn).reject ht hj hl h'
  have hr : Local (d:=d+1) (fixed r) Z.limit := Local.of_reg L.guide.factor.fixed_reg
  have hh : Jets Z 1 false (fun i ↦ fixed r * F i) := (Jets.fixed Z hr).mul hw.field
  obtain ⟨h₁,h₂,h₃,h₄⟩ := generators hB hz hm hh (hc.multiply hB hr hw.field)
  have hj := hh.chart (L.valid hz).1
  have hf : L.guide.U.full.Loss (Z.chart (L.valid hz).1)
      (inChart L.guide.p (fun i ↦ fixed r * F i)) :=
    ⟨h₁,h₂,h₃,_,h₄,Eventually.of_forall fun _ ↦ le_rfl⟩
  exact hf.reject ht hj hl h'

end Recovery.Compass.Plan

end RobustWave
