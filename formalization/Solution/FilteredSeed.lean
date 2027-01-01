module

public import Solution.ParameterFilter

/-! The background test and jet estimates with an availability condition on the mass parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

variable {g₀ : Fuel → Prop}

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

namespace Anchor
variable (Q₀ : Anchor G)

structure Checked (g₀ : Fuel → Prop) (r : X → ℝ) (T : Track d X W) (F : ι → Fuel) : Prop
    extends Route G T F where
  physical : T.limit ∈ cylinder B (J G.top)
  valid : ∀ᶠ i in R.l, (F i).Meets g₀ Q₀.threshold
  apron : ∀ᶠ i in R.l, Apron G r (F i) Q₀.width (T.atPt i)
  weighs : T.get (Q₀.H ∘ F) =ᶠ[R.l] W.val

structure Steady (g₀ : Fuel → Prop) (r : X → ℝ) (A : MassLaw d X) : Prop where
  weight : ∀ {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W} {F : ι → Fuel},
    Q₀.Checked g₀ r T F → Jets T 1 false (Q₀.H ∘ F)
  field : ∀ {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W} {F : ι → Fuel},
    Q₀.Checked g₀ r T F → ApproxField B (fixed r) T false (fun i ↦ A.atMass (F i).N)
      (Q₀.field ∘ F)
  deep : ∀ {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W} {F : ι → Fuel},
    Q₀.Checked g₀ r T F → (∀ᶠ i in R.l, G.pad < G.inside (T.atPt i)) →
      Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))
  core : ∀ {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W} {F : ι → Fuel},
    Q₀.Checked g₀ r T F → Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i)) →
      UnitAt W 0 (T.get (Q₀.score ∘ F))

variable {Q₀} {F : ι → Fuel}

theorem Checked.side (h : Q₀.Checked g₀ r T F) :
    Grade W 1 false (fun i ↦ G.side (F i).l (T.atPt i)) := by
  apply Grade.basic
  apply Poly.bdd (C:=1)
  filter_upwards [h.depth,h.weighs,W.pos] with i hi he hp
  change Q₀.H (F i) (T.atPt i) = W.val i at he
  simp only [normalized,Pi.div_apply,zpow_one,
    abs_of_pos (div_pos (G.side_pos ..) hp)]
  exact (div_le_one hp).mpr ((Q₀.major _ _ hi).trans_eq he)

theorem Checked.side_unit (h : Q₀.Checked g₀ r T F)
    (hn : ¬Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))) :
    Poly R (fun i ↦ Q₀.H (F i) (T.atPt i) / G.side (F i).l (T.atPt i)) := by
  let f := fun i ↦ G.side (F i).l (T.atPt i)
  have hp : ∀ᶠ i in R.l, normalized W 1 f i ≠ 0 := by
    filter_upwards [W.pos] with i hi
    exact div_ne_zero (G.side_pos ..).ne' (zpow_ne_zero _ hi.ne')
  have hh : Poly R (normalized W 1 f)⁻¹ :=
    by_contra fun hc ↦ hn (Grade.quick (h.thin.inverse hp hc))
  apply hh.congr
  filter_upwards [h.weighs] with i hi
  change Q₀.H (F i) (T.atPt i) = W.val i at hi
  simp [normalized,f,hi]

end Anchor

end Rays

end RobustWave
