module

public import Solution.KitSum

/-! A test of positive depth carries a diverging scale. An explicit thin exterior region suffices for all columns that can meet it. -/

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
  {w₀ : Bool} {U : Depot G r A}

def Apron (G : Front B b E o stat) (r : X → ℝ) (p₀ : Fuel) (w : ℕ) (q : ℝ × X) :=
  -(p₀.width w (2*G.level q))⁻¹ ≤ r q.2

theorem Apron.inner (G : Front B b E o stat) (p₀ : Fuel) (w : ℕ) (hq : 0 < G.depth q)
    (hr : 0 ≤ r q.2) : Apron G r p₀ w q :=
  (neg_nonpos.mpr (inv_pos.mpr (p₀.width_pos (by linarith [Front.level_gt hq] :
    1 ≤ 2*G.level q) w)).le).trans hr

theorem Apron.shrink (h : Apron G r p₀ w q) (hq : 0 < G.depth q) (hm : m ≤ w) :
    Apron G r p₀ m q := by
  have hp : 1 ≤ 2*G.level q := by linarith [Front.level_gt hq]
  exact le_trans (neg_le_neg (inv_anti₀ (p₀.width_pos hp m) (p₀.width_mono hp hm))) h

theorem Apron.valid (h : Apron G r p₀ w q) (hj : 1 ≤ J₀) (hu : J₀ ≤ 2*G.level q) :
    -(p₀.width w J₀)⁻¹ ≤ r q.2 := by
  have hp := p₀.pos
  have hh := zero_lt_one.trans_le hj
  refine le_trans (neg_le_neg (inv_anti₀ (p₀.width_pos hj w) ?_)) h
  unfold Fuel.width Fuel.scale
  gcongr

structure Route (G : Front B b E o stat) (T : Track d X W) (F : ι → Fuel) : Prop
    extends Journey R F (G.level ∘ T.atPt) where
  depth : ∀ᶠ i in R.l, 0 < G.depth (T.atPt i)

namespace Route
variable (h : Route G T F)
include h

theorem apron (w : ℕ) (hr : Rapid R (fun i ↦ min (r (T.atPt i).2) 0)) :
    ∀ᶠ i in R.l, Apron G r (F i) w (T.atPt i) := by
  have hp : Poly R (fun i ↦ (F i).width w (2*G.level (T.atPt i))) :=
    (h.carrier.mul ((Poly.const R 2).mul h.band)).pow w
  filter_upwards [(hr.mul hp).limit.eventually_const_lt (show (-1:ℝ) < 0 by norm_num),h.depth]
    with i hi hd
  have hh : 1 ≤ 2*G.level (T.atPt i) := by linarith [Front.level_gt hd]
  unfold Apron
  rw [←one_div,←neg_div]
  apply (div_le_iff₀ ((F i).width_pos hh w)).mpr
  exact hi.le.trans <| mul_le_mul_of_nonneg_right (min_le_left ..) ((F i).width_pos hh w).le

theorem pool (hv : Grade W 1 c (fun i ↦ G.side (F i).l (T.atPt i)))
    [IsManifold (Iₑ d) ∞ X] :
    Jets T 1 c (fun i ↦ G.pool (F i).l) :=
  Front.pool_jets (Eventually.of_forall fun i ↦ (F i).cost) h.cost h.depth h.band hv

end Route

namespace Depot

structure Line (U : Depot G r A) (T : Track d X W) (F : ι → Fuel) (w : ℕ)
    (J₁ : ι → ℝ) (Z : ι → ℝ × X) (w₀ : Bool) (I : ι → ColumnIndex d) : Prop where
  route : Route G T F
  order : 4 ≤ w
  room : ∀ᶠ i in R.l, U.Room (F i).μ
  center : ∀ᶠ i in R.l, U.Center (J₁ i) (Z i)
  live : ∀ᶠ i in R.l, U.Live (F i) w (J₁ i) (Z i) w₀ (I i) (T.atPt i)
  apron : ∀ᶠ i in R.l, Apron G r (F i) w (T.atPt i)

end Depot

end Rays

end RobustWave
