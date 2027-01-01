module

public import Solution.MovingPulse
public import Solution.AnchorControl
public import Solution.CoreRates

/-! The comparison weight agrees with the side sum near the support edge. When the sides are negligible, the scalar component alone supplies a lower bound. -/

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

namespace Pulse
variable (P : Pulse G)


def seed (r : X → ℝ) (p₀ : Fuel) := Core.value B (fixed r) (p₀.N • P.φ)

def base (r : X → ℝ) (p₀ : Fuel) := P.χ * P.seed r p₀

theorem base_nonneg (r : X → ℝ) (p₀ : Fuel) (q : ℝ × X) : 0 ≤ P.base r p₀ q :=
  mul_nonneg (P.nonneg q) (Core.positive ..).le

def start (r : X → ℝ) : Anchor G where
  H p₀ := G.pool p₀.l + P.base r p₀
  field := P.base r
  threshold := 0
  width := 0
  major p₀ q hd := (Front.side_pool hd _).trans (le_add_of_nonneg_right (P.base_nonneg r p₀ q))

theorem lower (ht : (P.start r).Test r T F)
    (hs : Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))) :
    UnitAt W 0 (T.get ((P.start r).score ∘ F)) := by
  have hh := ((Poly.const R (G.faces.card:ℝ)).mul_rapid (hs.fast rfl)).limit
  apply UnitAt.lower W (Poly.const R 4)
  filter_upwards [ht.weighs,ht.depth,W.pos,hh.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with i he hd hp hb
  change G.pool (F i).l (T.atPt i) + P.base r (F i) (T.atPt i) = W.val i at he
  simp only [Pi.mul_apply,normalized,Pi.div_apply,zpow_one,←mul_div_assoc,div_lt_iff₀ hp] at hb
  have hm := Front.pool_side hd (F i).lpos.le
  have ha : 1/2 ≤ P.base r (F i) (T.atPt i) / W.val i := (le_div_iff₀ hp).mpr (by linarith)
  have hh' : (P.start r).H (F i) (T.atPt i) = W.val i := he
  simp only [Track.get,Function.comp_apply,Anchor.score,size,Pi.add_apply,Pi.pow_apply,
    Pi.div_apply,hh']
  have hk : (P.start r).field (F i) (T.atPt i) = P.base r (F i) (T.atPt i) := rfl
  rw [hk]
  nlinarith only [ha, sq_nonneg (P.base r (F i) (T.atPt i) / W.val i - 1/2),
    sq_nonneg ((Lorentz.Repair.Q B ((P.start r).field (F i)) (T.atPt i)) / W.val i^2),
    sq_nonneg ((Lorentz.Repair.S B ((P.start r).field (F i)) (T.atPt i)) / W.val i^3),
    sq_nonneg ((Lorentz.Repair.Z B ((P.start r).field (F i)) (T.atPt i)) / W.val i^4)]

end Pulse

end Rays

end RobustWave
