module

public import Solution.ChartPassage

/-! Tracks of chart points, including perturbations across the Dirichlet wall. -/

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


def coordinates (L : ChartBlock B r) := coord (d:=d+1) L.guide.p

structure Plot (P₀ : Plan B r) (L : ChartBlock B r)
    (R₁ : Scale ι) (p₁ : ι → Fuel) (Y : ι → ℝ × X) (z : ℝ × X) : Prop where
  course : Course R₁ p₁
  along : Tendsto Y R₁.l (𝓝 z)
  mem : ∀ᶠ i in R₁.l, (Y i).2 ∈ L.K ∧ (Y i).2 ∈ B.D
  time : |z.1| < P₀.b
  body : z.2 ∈ B.D
  chart : z.2 ∈ L.K

namespace Plot
variable (h : Plot P₀ L R₁ p₁ Y q₀)
include h

omit [T2Space X] in
theorem limit : Tendsto (coordinates L ∘ Y) R₁.l (𝓝 (coordinates L q₀)) :=
  (coord_regular (z:=q₀) (L.valid h.chart).1).continuousAt.tendsto.comp h.along

omit [T2Space X] in
theorem lifted (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i))
    (hc : CloseBy R₁ H (place L M ∘ Y)) :
    Tendsto H R₁.l (𝓝 (place L M q₀)) ∧
    CloseBy R₁ (up L.guide M ∘ H) (coordinates L ∘ Y) := by
  have hl : Tendsto (place L M ∘ Y) R₁.l (𝓝 (place L M q₀)) :=
    (down_reg L.guide M).continuous.continuousAt.tendsto.comp h.limit
  refine ⟨hc.tendsto hl,Rapid.congr (hc.map hl (up_reg L.guide M).contDiffAt) ?_⟩
  exact ha.mono fun i hi ↦ congrArg (dist (up L.guide M (H i))) hi.returns

omit [T2Space X] in
theorem border (hc : CloseBy R₁ T (coordinates L ∘ Y)) :
    ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (decode L.guide.p (T i)).2 := by
  have hp := (L.valid h.chart).2.atPoint.profile
  have hd : CloseBy R₁ ((L.guide.R ∘ Prod.snd) ∘ T)
      ((L.guide.R ∘ Prod.snd) ∘ (coordinates L ∘ Y)) :=
    hc.map h.limit (hp.reg.comp contDiff_snd).contDiffAt
  have he := (hc.tendsto h.limit).snd_nhds.eventually hp.eq
  filter_upwards [hd (-1),h.mem,he] with i hi hm hh
  change |dist (L.guide.R (T i).2) (L.guide.R ((cₗ) (Y i).2))| ≤ _ at hi
  rw [Real.dist_eq,abs_abs,factor_eq hm.1,zpow_neg_one] at hi
  have hr := P₀.factor.nonnegative hm.2
  change L.guide.R (T i).2 = r (decode L.guide.p (T i)).2 at hh
  linarith [(abs_le.mp hi).1]

omit [T2Space X] in
theorem shift (hc : CloseBy R₁ T (coordinates L ∘ Y)) :
    ∃ W : Weight R₁, ∃ Z : Track (d+1) X W, Z.atPt = decode L.guide.p ∘ T ∧
      Z.limit = q₀ ∧ Z.get (P₀.weight ∘ p₁) = W.val ∧
      coordinates L ∘ Z.atPt =ᶠ[R₁.l] T := by
  have ht := hc.tendsto h.limit
  have hs := (L.valid h.chart).1
  have hk : (coordinates L q₀).2 ∈ (cₗ).target := (cₗ).map_source hs
  have hh := (decode_regular (z:=coordinates L q₀) hk).continuousAt.tendsto.comp ht
  rw [show decode L.guide.p (coordinates L q₀) = q₀ from decode_coord hs] at hh
  let W : Weight R₁ := ⟨fun i ↦ P₀.weight (p₁ i) (decode L.guide.p (T i)),
    Eventually.of_forall fun _ ↦ P₀.weight_pos ..⟩
  refine ⟨W,⟨_,_,hh⟩,rfl,rfl,rfl,?_⟩
  exact (ht.eventually (target_near (z:=coordinates L q₀) hk)).mono fun _ hi ↦ coord_decode hi

end Plot

omit [IsManifold Iₘ ∞ X] in
theorem plot (h : Course R₁ p₁) (hs : s < P₀.b)
    (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i)) :
    ∃ q, Plot P₀ L R₁ p₁ Y q := by
  obtain ⟨q,hq,ht⟩ := h.thin.compact (isCompact_Icc.prod P₀.body.2.1)
    (ha.mono fun _ hi ↦ ⟨hi.1,hi.2.1.2.2.1⟩)
  have := h.thin.live
  exact ⟨q,h,ht,ha.mono fun _ hi ↦ ⟨hi.2.1.2.1,hi.2.1.2.2.1⟩,(abs_le.mpr hq.1).trans_lt hs,
    hq.2,L.compact.isClosed.mem_of_tendsto ht.snd_nhds (ha.mono fun _ hi ↦ hi.2.1.2.1)⟩

end Recovery.Compass.Plan

end RobustWave
