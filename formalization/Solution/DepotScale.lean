module

public import Solution.DepotCover

/-! All mesh and aperture conditions are met simultaneously by taking the outer scale sufficiently large, independently of the band. -/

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

namespace Depot
variable (U : Depot G r A) {D₀ : Mode d n} {j' : ℕ} {ν K τ : ℝ}


def drop := dropSize U.P.c U.P.K U.τ
def slope := U.drop / (2*(U.cap+1)^2)
def freq (J₀ : ℝ) := J₀/U.τ

theorem drop_pos : 0 < U.drop := Rays.drop_pos U.P.pos U.P.scale U.pos
theorem slope_pos : 0 < U.slope := by
  have : 0 < U.cap := zero_lt_one.trans_le U.bound
  have := U.drop_pos
  unfold slope
  positivity

theorem freq_inv (J₀ : ℝ) : (U.freq J₀)⁻¹ = U.τ/J₀ := inv_div _ _

structure Room (μ : ℝ) : Prop where
  panel : U.P.N ≤ μ
  size : 12*max U.P.K U.L ≤ μ
  wide : 4*(U.P.K+1)/U.τ ≤ μ
  gain : U.P.K/U.drop ≤ μ

theorem room : ∀ᶠ μ : ℝ in atTop, U.Room μ := by
  filter_upwards [eventually_ge_atTop U.P.N,eventually_ge_atTop (12*max U.P.K U.L),
    eventually_ge_atTop (4*(U.P.K+1)/U.τ),eventually_ge_atTop (U.P.K/U.drop)]
    with μ h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

variable {U}
namespace Room
variable (h : U.Room p₀.μ) (hw : 4 ≤ w) (hj : 1 ≤ J₀)
include h hw hj

theorem panel_le : U.P.N ≤ p₀.width w J₀ ∧ U.P.N*|p₀.N| ≤ p₀.width w J₀ := by
  have hn := p₀.large_mul hj
  refine ⟨(h.panel.trans hn).trans (p₀.scale_le_width hj (by omega)),?_⟩
  apply le_trans _ (p₀.width_mono hj (show 2 ≤ w by omega))
  rw [Fuel.width,pow_two]
  exact mul_le_mul (h.panel.trans hn) (p₀.carrier.trans hn) (abs_nonneg _) (p₀.scale_pos hj).le

theorem score {v : ℝ} (hv : v ≤ max U.P.K U.L * (p₀.width w J₀)⁻¹) :
    12*p₀.l*J₀^3 * v ≤ 1 := by
  have hp := p₀.lpos
  have hj' := zero_lt_one.trans_le hj
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 12*p₀.l*J₀^3)).trans
  rw [←mul_assoc,←div_eq_mul_inv,div_le_one (p₀.width_pos hj w)]
  have hh := mul_le_mul h.size p₀.budget hp.le p₀.pos.le
  have hz : p₀.μ * p₀.μ * J₀^3 ≤ p₀.width w J₀ := by
    rw [Fuel.width,Fuel.scale,mul_pow,←sq]
    exact mul_le_mul (pow_le_pow_right₀ p₀.one (by omega)) (pow_le_pow_right₀ hj (by omega))
      (by positivity) (pow_nonneg p₀.pos.le _)
  linarith only [hz,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ J₀^3)]

theorem gain_bound : J₀^2*U.P.K*(p₀.width w J₀)⁻¹ ≤ U.drop := by
  rw [←div_eq_mul_inv,div_le_iff₀ (p₀.width_pos hj w)]
  have hh := (div_le_iff₀ U.drop_pos).mp h.gain
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg J₀),
    mul_le_mul_of_nonneg_left (p₀.width_lower hj (n:=w) (j:=2) (by omega) (by omega)) U.drop_pos.le]

theorem wide_le :
    U.P.K*J₀*(p₀.width w J₀)⁻¹ ≤ U.τ/4 ∧ (p₀.width w J₀)⁻¹ < (U.freq J₀)⁻¹/2 := by
  have hk := U.P.scale
  have hj' := zero_lt_one.trans_le hj
  have hh := (div_le_iff₀ U.pos).mp h.wide
  have hl := mul_le_mul_of_nonneg_right hh hj'.le
  have hu := mul_le_mul_of_nonneg_left (p₀.scale_le_width hj (show 1 ≤ w by omega)) U.pos.le
  rw [Fuel.scale] at hu
  have hp := p₀.width_pos hj w
  constructor
  · rw [←div_eq_mul_inv,div_le_iff₀ hp]
    nlinarith
  rw [freq_inv]
  field_simp
  nlinarith

omit hw in
theorem bulk_limit (hm : m+1 ≤ w) :
    U.P.K*(2*(p₀.width w J₀)⁻¹) < (p₀.width m J₀)⁻¹ := by
  have hk := U.P.scale
  have hh := h.size
  have hp := p₀.width_pos hj m
  have ht := p₀.width_pos hj w
  have hu : 2*U.P.K < p₀.scale J₀ :=
    lt_of_lt_of_le (by linarith [le_max_left U.P.K U.L]) (p₀.large_mul hj)
  have hl := p₀.width_mono hj hm
  rw [show p₀.width (m+1) J₀ = p₀.width m J₀ * p₀.scale J₀ from pow_succ ..] at hl
  field_simp
  linarith only [mul_lt_mul_of_pos_left hu hp,hl]

end Room


end Depot

end Rays

end RobustWave
