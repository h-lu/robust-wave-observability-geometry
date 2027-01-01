module

public import Solution.BandKit

/-! The finite set of coefficients needed at a point has polynomial cardinality, uniformly along a moving band. -/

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
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

namespace Kit
variable (V : Kit G r A n) {U : Depot G r A} {F : ι → Fuel} {Z : ι → ℝ × X} {a₀ : ℕ}


open Module

theorem row_count (p₀ : Fuel) (U : Depot G r A) (j : ℕ) :
    ((V.row p₀ U j).card : ℝ) ≤
      U.count p₀ V.w (bandNo j) * (Fintype.card (ColumnIndex d):ℝ) := by
  simp only [row,Finset.card_product,Finset.card_singleton,Finset.card_univ,one_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (U.mesh_count ..) (Nat.cast_nonneg _)

theorem block_count (p₀ : Fuel) (m : ℕ) (U : Depot G r A) :
    ((V.block p₀ m U).card:ℝ) ≤ m * (U.count p₀ V.w m * (Fintype.card (ColumnIndex d):ℝ)) := by
  have hh : (V.block p₀ m U).card ≤ ∑ j ∈ Finset.range m, (V.row p₀ U j).card :=
    Finset.card_biUnion_le
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_card_nsmul _ _ (U.count p₀ V.w m * (Fintype.card (ColumnIndex d):ℝ)) _)
  · simp
  intro j hj
  have hp : 0 < U.boundRad := by unfold Depot.boundRad; have := U.P.radius; positivity
  have ht := p₀.pos
  have he : bandNo j ≤ m := by unfold bandNo; exact_mod_cast Finset.mem_range.mp hj
  have hb := bandNo_pos j
  apply (V.row_count ..).trans
  unfold Depot.count Fuel.width Fuel.scale
  gcongr

theorem blocks_poly (U : Depot G r A) {J : ι → ℕ}
    (hm : Poly R (fun i ↦ (F i).μ)) (hj : Poly R (fun i ↦ (J i:ℝ))) :
    Poly R (fun i ↦ ((V.block (F i) (J i) U).card:ℝ)) := by
  have hh := ((Poly.const R (3*U.boundRad)).mul (((hm.mul hj).pow V.w).pow U.P.n)).pow
    (finrank ℝ (Site d))
  apply (hj.mul (hh.mul (Poly.const R (Fintype.card (ColumnIndex d):ℝ)))).mono
  exact Eventually.of_forall fun i ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (V.block_count ..).trans (le_abs_self _)

theorem keys_poly {J : ι → ℕ} (hm : Poly R (fun i ↦ (F i).μ))
    (hj : Poly R (fun i ↦ (J i:ℝ))) :
    Poly R (fun i ↦ ((V.keys (F i) (J i)).card:ℝ)) := by
  apply (Poly.sum (s:=V.deck.s) (fun U _ ↦ V.blocks_poly U hm hj)).mono
  filter_upwards with i
  rw [abs_of_nonneg (Nat.cast_nonneg _),Finset.sum_apply]
  apply le_trans _ (le_abs_self _)
  rw [←Nat.cast_sum]
  exact Nat.cast_le.mpr Finset.card_biUnion_le

theorem cutoff_poly (hh : Journey R F (G.level ∘ Z)) :
    Poly R (fun i ↦ (cutoff G (Z i):ℝ)) := by
  apply (((Poly.const R 4).mul hh.band).add (Poly.const R 1)).mono
  filter_upwards [hh.one] with i hi
  change 1 ≤ G.level (Z i) at hi
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*G.level (Z i))).le.trans (le_abs_self _)

theorem local_count (hh : Journey R F (G.level ∘ Z)) :
    Poly R (fun i ↦ ((V.keys (F i) (cutoff G (Z i))).card:ℝ)) :=
  V.keys_poly hh.carrier (cutoff_poly hh)


end Kit

end Rays

end RobustWave
