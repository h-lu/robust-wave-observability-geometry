module

public import Solution.KitPermit
public import Solution.OneArray

/-! Allocation of a common summable exceptional measure budget over all panels and all bands, with a polynomial reciprocal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}
open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ}
  {Y : ι → Site d} {L₁ : ι → Site n} {U : Depot G r A}
  {V : Kit G r A n} {Q₀ : Anchor G} {H₀ : Family ι X} {u : ι → Coeff G r A}
  {y : Coeff G r A} {j₀ : ℕ} {t₁ : ι → ℕ} {D₀ : Mode d n}


namespace Kit

def portion (V : Kit G r A n) (j : ℕ) := (1 + (V.deck.s.card:ℝ))⁻¹ * share j

def quota (V : Kit G r A n) (k : V.deck.s × ℕ) := V.portion k.2

theorem portion_mem (V : Kit G r A n) (j : ℕ) : V.portion j ∈ Ioc (0:ℝ) 1 := by
  have hs := share_mem j
  exact ⟨mul_pos (by positivity) hs.1,(mul_le_of_le_one_left hs.1.le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))).trans hs.2⟩

theorem quota_sum (V : Kit G r A n) : Summable V.quota :=
  (summable_prod_of_nonneg (f:=V.quota) (fun k ↦ (V.portion_mem k.2).1.le)).mpr
    ⟨fun _ ↦ share_sum.mul_left _,(hasSum_fintype _).summable⟩

theorem quota_risk (V : Kit G r A n) : 2 * ∑' k, V.quota k < 1 := by
  rw [V.quota_sum.tsum_prod,tsum_fintype]
  simp only [quota,portion,tsum_mul_left,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_coe]
  have hh : (V.deck.s.card:ℝ) * (1 + (V.deck.s.card:ℝ))⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv,div_le_one (by positivity)]; linarith
  have hs : 0 ≤ ∑' j, share j := tsum_nonneg (fun j ↦ (share_mem j).1.le)
  rw [←mul_assoc (V.deck.s.card:ℝ)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs hh) (by norm_num)).trans_lt share_risk

theorem inv_portion (V : Kit G r A n) (hb : Poly R (bandNo ∘ t₁)) :
    Poly R (fun i ↦ V.portion (t₁ i))⁻¹ := by
  apply (((Poly.const R reserve).mul (hb.pow 2)).mul (Poly.const R (1+V.deck.s.card))).congr
  exact Eventually.of_forall fun _ ↦ by simp [portion,share,allowance,bandNo,mul_comm]

theorem cover_price (hh : Passage R F (bandNo ∘ t₁)) (m : ℕ) :
    Poly R (fun i ↦ cost (F i) (t₁ i) m) := by
  have hp : Poly R (fun i ↦ budget (F i) (t₁ i) m) := hh.journey.poly.pow m
  exact ((Poly.const R 30).add ((Poly.const R 30).mul hp)).add
    ((Poly.const R 4).mul (hp.pow 2))
end Kit

end Rays

end RobustWave
