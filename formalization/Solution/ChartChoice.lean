module

public import Solution.ChartPermit

/-! Simultaneous selection on all the wall and interior charts by a finite union estimate. -/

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


def quota (P₀ : Plan B r) := (1 + 8*(P₀.grid.blocks.card : ℝ))⁻¹

def misses (M : Mode (d+1) n) (D₀ : P₀.Collection p₀) (s : ℝ) (j m : ℕ) :=
  ⋃ L : P₀.grid.blocks, failure (cost p₀ m) P₀.quota (points L.val M P₀ s j p₀)
    (reads L.val M D₀)

structure Won (M : Mode (d+1) n) (D₀ : P₀.Collection p₀) (s : ℝ) (j m : ℕ)
    (v : ℕ → ℝ) : Prop where
  mem : v ∈ cube ℕ
  win : ∀ L ∈ P₀.grid.blocks, ∀ z, Eligible L M P₀ s j p₀ z →
    Select.cutoff n (cost p₀ m) P₀.quota < (reads L M D₀ (place L M z) v).size

section
omit [IsManifold Iₘ ∞ X] [T2Space X]

theorem quota_mem (P₀ : Plan B r) : P₀.quota ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold quota; positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

theorem success (hv : v₀ ∈ cube ℕ) (he : v₀ ∉ misses M D₀ s j m) :
    Won M D₀ s j m v₀ := by
  refine ⟨hv,fun L hL z hz ↦ lt_of_not_ge fun hh ↦ ?_⟩
  exact he (mem_iUnion.mpr ⟨⟨L,hL⟩,hv,place L M z,⟨z,hz,rfl⟩,hh⟩)

theorem Issued.risk (h : Issued M D₀ s j m) : Select.risk (misses M D₀ s j m) ≤ 1/4 := by
  unfold misses
  apply le_trans (risk_count _ (hasSum_fintype (fun _ : P₀.grid.blocks ↦ 2 * P₀.quota)).summable
    (fun k ↦ risk_level (h.site k.property) P₀.quota_mem))
  rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,quota,
    ←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

theorem choose {w : ℕ} (hf : Issued .wall D₀ s 0 w) (hb : Issued .bulk D₀ s j m) :
    ∃ v, Won .wall D₀ s 0 w v ∧ Won .bulk D₀ s j m v := by
  have hh : risk (misses .wall D₀ s 0 w ∪ misses .bulk D₀ s j m) < 1 :=
    risk_union.trans_lt (by linarith [hf.risk,hb.risk])
  obtain ⟨v,hv,he⟩ := Select.choose hh
  exact ⟨v,success hv (fun hx ↦ he (Or.inl hx)),success hv (fun hx ↦ he (Or.inr hx))⟩

theorem Course.price (h : Course R₁ p₁) (m : ℕ) :
    Poly R₁ (fun i ↦ cost (p₁ i) m) := by
  have hm := h.mu.pow m
  exact ((Poly.const R₁ 30).add ((Poly.const R₁ 30).mul hm)).add
    ((Poly.const R₁ 4).mul (hm.pow 2))

theorem reading_unit (W : Weight R₁) (h : Course R₁ p₁)
    (hL : L ∈ P₀.grid.blocks) (hw : ∀ᶠ i in R₁.l, Won M (D i) s j m (v₁ i))
    (ha : ∀ᶠ i in R₁.l, Eligible L M P₀ s j (p₁ i) (Y i)) :
    UnitAt W 0 (fun i ↦ (reading (measure L M (p₁ i) (P₀.weight (p₁ i) (Y i))⁻¹
      ((D i).field (v₁ i)) (Y i))).size) := by
  apply unit_of_cutoff n (h.price m) (m:=fun _ ↦ P₀.quota) (Poly.const R₁ _)
  filter_upwards [hw,ha] with i hi hh
  refine ⟨high ..,P₀.quota_mem.1,?_⟩
  rw [←hh.data_eq]
  exact hi.win L hL (Y i) hh

end

end Recovery.Compass.Plan

end RobustWave
