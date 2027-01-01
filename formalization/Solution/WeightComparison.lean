module

public import Solution.StationaryEstimates

/-! Comparison of the generator sums for two positive weights differing by at most a factor two. -/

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
variable {o : X} {E : Set (ℝ × X)} {G₀ : Front B b₀ E o True}
variable (D₀ : Layout G₀ r)


theorem compare_term {w h x : ℝ} (hp : 0 < w) (hq : 0 < h)
    (hh : h ≤ 2*w) (n : ℕ) (hn : n ≤ 4) :
    (x / w^n)^2 ≤ 256 * (x / h^n)^2 := by
  have he : h^n ≤ 16 * w^n := by
    apply (pow_le_pow_left₀ hq.le hh n).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp.le n)
    exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hn).trans (by norm_num)
  have hl := pow_le_pow_left₀ (pow_nonneg hq.le n) he 2
  rw [mul_pow,show (16:ℝ)^2=256 by norm_num] at hl
  rw [div_pow,div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hl (sq_nonneg x) using 1
  ring

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem compare_size {w h f : ℝ × X → ℝ} (hp : 0 < w q₀) (hq : 0 < h q₀)
    (hh : h q₀ ≤ 2 * w q₀) : size B f w q₀ ≤ 256 * size B f h q₀ := by
  have he (x : ℝ) (n : ℕ) (hn : n ≤ 4) := compare_term (x:=x) hp hq hh n hn
  simp only [size,Pi.add_apply,Pi.pow_apply,Pi.div_apply,mul_add]
  exact add_le_add (add_le_add (add_le_add (by simpa using he (f q₀) 1 (by decide))
    (he _ 2 (by decide))) (he _ 3 (by decide))) (he _ 4 le_rfl)

namespace Layout
variable (h : D₀.anchor.Checked D₀.P.Available r Z p₁)
    (hs : Grade W 1 true (fun i ↦ G₀.side (p₁ i).l (Z.atPt i)))
include h hs

omit [T2Space X] [IsManifold Iₘ ∞ X]

theorem central :
    ∀ᶠ i in R₁.l, 2*D₀.C.a < G₀.inside (Z.atPt i) ∧
      D₀.anchor.H (p₁ i) (Z.atPt i) ≤ 2 * D₀.P.weight (p₁ i) (Z.atPt i) := by
  have hh := ((Poly.const R₁ ((G₀.faces.card:ℝ)+1)).mul_rapid (hs.fast rfl)).limit
  filter_upwards [h.weighs,h.depth,W.pos,hh.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with i he hd hp hb
  have hw : D₀.anchor.H (p₁ i) (Z.atPt i) = W.val i := he
  change G₀.pool (p₁ i).l (Z.atPt i) + D₀.base (p₁ i) (Z.atPt i) = W.val i at he
  simp only [Pi.mul_apply,normalized,Pi.div_apply,zpow_one,←mul_div_assoc,div_lt_iff₀ hp] at hb
  have hm := Front.pool_side hd (p₁ i).lpos.le
  have hc : 2*D₀.C.a < G₀.inside (Z.atPt i) := by
    by_contra! hl
    linarith [D₀.bump_small (p₁ i) hl]
  refine ⟨hc,?_⟩
  rw [hw,←D₀.base_on (p₁ i) (D₀.large _ hc.le)]
  linarith [G₀.side_pos (p₁ i).l (Z.atPt i)]

end Layout

end Recovery.Compass.Plan

end RobustWave
