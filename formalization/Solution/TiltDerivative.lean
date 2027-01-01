module

public import Solution.WallUnitField

/-! A second derivative along the wall has the favorable sign at a glancing contact. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}


def sweepWall (V : Vec d → Vec d) (f : Site d → ℝ) (y : Site d) :=
  fderiv ℝ f y (nullV (V y.2))

theorem sweepWall_reg (hf : Sm f) (hv : SmAt V₀ z.2) :
    SmAt (sweepWall V₀ f) z :=
  (hf.fderiv_right (m:=∞) (by simp)).contDiffAt.clm_apply
    (contDiffAt_const.prodMk (hv.comp z contDiffAt_snd))

theorem sweepWall_rate (hf : Sm f) (hv : SmAt V₀ z.2) (he : V₀ z.2 = v) :
    fderiv ℝ (sweepWall V₀ f) z (nullV v) =
      fderiv ℝ (fderiv ℝ f) z (nullV v) (nullV v) +
      fderiv ℝ f z (0,fderiv ℝ V₀ z.2 v) := by
  have ht := along (hf.fderiv_right (m:=∞) (by simp)).contDiffAt (x:=z) (nullV v)
  have hh := ht.clm_apply ((hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk (along hv v))
  have he' := (along (sweepWall_reg hf hv) (x:=z) (nullV v)).unique hh
  simpa [nullV,he,add_comm] using he'

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Boundary.tilt (hw : WeakWall B) (hb : Boundary B p ρ z.2)
    (hf : Sm f) (hg : GoodDir B p z.2 (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) v)
    (ho : 0 < fderiv ℝ f z (0,unitOut B p ρ z.2)) (hv : fderiv ℝ ρ z.2 v = 0) :
    ∃ V : Vec d → Vec d, V z.2=v ∧
      (∀ᶠ y in 𝓝 z.2, SmAt V y ∧ fderiv ℝ ρ y (V y)=0 ∧ gForm B p y (V y) (V y) = 1) ∧
      fderiv ℝ (sweepWall V f) z (nullV v) < 0 := by
  obtain ⟨V,he,hs,ha⟩ := hb.unit_field hB hg.1.1.1 hv
  refine ⟨V,he,hs,?_⟩
  let e := spaceHess B p z.2 ρ v v / fderiv ℝ ρ z.2 (unitOut B p ρ z.2)
  have hp : 0 ≤ e := div_nonneg (hb.curved hB hw hv) (Flight.unit_positive hb).le
  rw [sweepWall_rate hf hs.self_of_nhds.1 he,ha]
  have hh : ((0:ℝ),-gamma B p z.2 v v - e • unitOut B p ρ z.2) =
      -kick B p z.2 v - e • ((0:ℝ),unitOut B p ρ z.2) := by simp [kick]
  rw [hh,map_sub,map_neg,map_smul,smul_eq_mul]
  have ht := hg.2
  unfold TestValue at ht
  linarith [mul_nonneg hp ho.le]

end Rays

end RobustWave
