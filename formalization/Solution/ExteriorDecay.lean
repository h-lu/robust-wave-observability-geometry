module

public import Solution.FlatGermPower

/-! Flat germs on a one-sided shrinking collar are rapidly small on the larger scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Lorentz.Repair Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track d (Vec d) W}
   {F G : Family ι (Vec d)} {c : Bool}
open Rays.Divide
variable {z₀ : Site d} {ρ : Site d → ℝ}


structure Slower (S R₁ : Scale ι) : Prop where
  same : S.l = R₁.l
  cap : ∃ m : ℤ, ∀ f, Poly S f → Below R₁ m f

variable {S : Scale ι} {A : Weight S}

def follow (h : Slower S R₁) (A : Weight S) (Z : Track d (Vec d) W) : Track d (Vec d) A :=
  ⟨Z.atPt,Z.limit,by rw [h.same];exact Z.tend⟩

theorem InsideZero.rapid (h : InsideZero ρ Z.limit F) (hf : Mild A Z.limit F)
    (ht : Thin S) (hr : Divide.Regular ρ Z.limit) (hs : Sm ρ) (hd : Slower S R₁)
    (hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ ρ (Z.atPt i)) :
    Rapid R₁ (fun i ↦ F i (Z.atPt i)) := by
  obtain ⟨m,hm⟩ := hd.cap
  intro j
  let k := (m-j).toNat
  obtain ⟨G,hg,he⟩ := h.factor hf ht hr hs k
  have hh := hm _ (zero_plain (Mild.jets (Z:=follow hd A Z) hg).value)
  apply Below.relax (e:=-((k:ℕ):ℤ)+m) _ (by unfold k; omega)
  filter_upwards [hh,hb,Z.tend.eventually he,Z.tend.eventually h,R₁.pos] with i hi hb he hz hp
  change |G i (Z.atPt i)| ≤ _ at hi
  rcases lt_or_ge 0 (ρ (Z.atPt i)) with h₁|h₁
  · rw [hz h₁ i,abs_zero];exact (zpow_pos hp _).le
  rw [he i,abs_mul,abs_pow,abs_of_nonpos h₁,zpow_add₀ hp.ne',zpow_neg,zpow_natCast,
    ←inv_pow]
  exact mul_le_mul (pow_le_pow_left₀ (neg_nonneg.mpr h₁) (neg_le.mp hb) k) hi
    (abs_nonneg _) (by positivity)

theorem InsideZero.jets (h : InsideZero ρ Z.limit F) (hf : Mild A Z.limit F)
    (ht : Thin S) (hr : Divide.Regular ρ Z.limit) (hs : Sm ρ) (hd : Slower S R₁)
    (hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ ρ (Z.atPt i)) :
    Jets Z 0 true F := by
  obtain ⟨G,hg,he⟩ := hf
  have hm : Mild A Z.limit F := ⟨G,hg,he⟩
  apply Waves.word_criterion
  · filter_upwards [Z.tend.eventually he.eventually_nhds] with i hi
    exact (StarFront.Kernel.local_flat (hg.reg i) _).congr (hi.mono fun _ h ↦ (h i).symm)
  intro w
  apply Grade.quick
  rw [normalized_zero]
  exact (h.words hs w).rapid (hm.words w) ht hr hs hd hb

end Recovery

end RobustWave
