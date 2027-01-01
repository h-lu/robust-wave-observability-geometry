module

public import Solution.DepotRoute

/-! A sequence of active centers gives a valid train. All normalization costs and all cutoff errors are accounted for. -/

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

open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ} {I : ι → ColumnIndex d}
  {w₀ : Bool} {U : Depot G r A} {B₀ : ι → ℕ} {c₀ : Bool}
namespace Depot.Line
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
  (h : U.Line T F w J₁ Z w₀ I)
include h


theorem properties :
    ∀ᶠ i in R.l, T.atPt i ∈ U.P.outer ∧
      (1 ≤ J₁ i ∧ G.level (T.atPt i) ≤ 4*J₁ i ∧ J₁ i ≤ 4*G.level (T.atPt i)) ∧
      -((F i).width w (J₁ i))⁻¹ ≤ r (T.atPt i).2 := by
  filter_upwards [h.center,h.room,h.live,h.apron] with i hi hr hl ha
  obtain ⟨hq,_,hd,he,hu⟩ := hi.reach hr h.order hl
  exact ⟨hq,⟨hi.band.2.1,hu,by linarith [Front.level_gt hd]⟩,ha.valid hi.band.2.1 he⟩

theorem growth : Poly R J₁ ∧ (∀ᶠ i in R.l, R.ρ i ≤ (F i).scale (J₁ i)^4) ∧
    ∀ a : ℝ, 0 < a → Rapid R (fun i ↦ exp (-a*(F i).l*J₁ i)) :=
  h.route.band_change (h.properties.mono fun _ hi ↦ hi.2.1)

theorem train : U.P.Train T (fun i ↦ U.setup (F i) w (J₁ i) (Z i)) (U.freq ∘ J₁) := by
  obtain ⟨hh,hg,_⟩ := h.growth
  refine ⟨h.route.thin,?_,h.properties.mono fun _ hi ↦ hi.1,?_,(h.route.carrier.mul hh).pow w,?_⟩
  · filter_upwards [h.room,h.center] with i hi he
    exact he.exposure hi h.order
  · filter_upwards [hg,h.center] with i hi he
    exact hi.trans ((F i).width_mono he.band.2.1 h.order)
  · apply (hh.mul (Poly.const R U.τ⁻¹)).congr
    exact Eventually.of_forall fun _ ↦ (div_eq_mul_inv ..).symm

theorem reduce (ha : c₀ = true → Tendsto B₀ R.l atTop) :
    Grade W 0 c₀ (fun i ↦ ((F i).width (B₀ i) (J₁ i))⁻¹) := by
  constructor
  · rw [normalized_zero]
    apply Poly.bdd (C:=1)
    filter_upwards [h.center] with i hi
    rw [abs_of_pos (inv_pos.mpr ((F i).width_pos hi.band.2.1 _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ ((F i).scale_one hi.band.2.1))
  intro hc
  rw [normalized_zero]
  intro j
  let m := (-j).toNat
  apply Below.relax (e:=-(m:ℤ)) _ (by unfold m; omega)
  filter_upwards [h.center,h.growth.2.1,R.pos,(ha hc).eventually (eventually_ge_atTop (4*m))]
    with i hi hg hp hb
  rw [abs_of_pos (inv_pos.mpr ((F i).width_pos hi.band.2.1 _)),zpow_neg,zpow_natCast]
  apply inv_anti₀ (pow_pos hp m)
  apply (pow_le_pow_left₀ hp.le hg m).trans
  rw [←pow_mul]
  exact (F i).width_mono hi.band.2.1 hb

end Depot.Line

end Rays

end RobustWave
