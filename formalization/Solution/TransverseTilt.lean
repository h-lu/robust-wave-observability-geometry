module

public import Solution.BrokenGlance

/-! Open conditions on the ray direction and the wall incidence of a supporting jet. -/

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


def GoodDir (B : Body d X) (p : X) (x : Vec d) (l : Cov d)
    (H : TwoForm (Site d)) (v : Vec d) :=
  Flex B p x l v ∧ TestValue B p x l H v < 0

def Crosses (B : Body d X) (p : X) (x : Vec d) (l : Cov d) (v : Vec d) :=
  (chartAt (Vec d) p).symm x ∈ frontier B.D →
    ∃ ρ, Boundary B p ρ x ∧ 0 < l (0,unitOut B p ρ x) ∧ fderiv ℝ ρ x v ≠ 0

def Pierces (B : Body d X) (p : X) (up : Prop) (x : Vec d)
    (l : Cov d) (H : TwoForm (Site d)) :=
  (up → l (1,0) < 0) ∧ ∃ v, GoodDir B p x l H v ∧ Crosses B p x l v

def Strong (B : Body d X) (p : X) (up : Prop) (f : Site d → ℝ) (z : Site d) :=
  SmAt f z ∧ z.2 ∈ (chartAt (Vec d) p).target ∧
    Pierces B p up z.2 (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z)

variable {Y : Type*} [TopologicalSpace Y] {a₀ : Y}
  {A₀ : Y → Vec d} {V₁ : Y → Vec d} {L₁ : Y → Cov d} {H₁ : Y → TwoForm (Site d)}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem GoodDir.near (hg : GoodDir B p (A₀ a₀) (L₁ a₀) (H₁ a₀) (V₁ a₀))
    (hx : A₀ a₀ ∈ (chartAt (Vec d) p).target)
    (ha : ContinuousAt A₀ a₀) (hl : ContinuousAt L₁ a₀)
    (hh : ContinuousAt H₁ a₀) (hv : ContinuousAt V₁ a₀) :
    ∀ᶠ a in 𝓝 a₀, Light B p (A₀ a) (L₁ a) (V₁ a) →
      GoodDir B p (A₀ a) (L₁ a) (H₁ a) (V₁ a) := by
  have hc : ContinuousAt (fun a ↦ TestValue B p (A₀ a) (L₁ a) (H₁ a) (V₁ a)) a₀ := by
    have hγ := hB.gamma_cont ha hx hv hv
    unfold TestValue kick nullV
    fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hg.2),
    ((ha.prodMk_nhds hl).prodMk_nhds hv).eventually (hg.1.stable hB hx)] with a hn hf
  exact fun h ↦ ⟨hf h,hn⟩

theorem GoodDir.turn (hg : GoodDir B p x l H w) (hb : Boundary B p ρ x)
    (hn : 0 < l (0,unitOut B p ρ x))
    (hu : gForm B p x v v = 1) (hp : 0 < gForm B p x w v)
    (hv : fderiv ℝ ρ x v = 0) (hl : l (1,v) ≠ 0) :
    ∃ y, GoodDir B p x l H y ∧ fderiv ℝ ρ x y ≠ 0 := by
  by_cases hw : fderiv ℝ ρ x w = 0
  · have ho : l (0,sharp B p x (fderiv ℝ ρ x)) ≠ 0 := by
      intro h
      have he : ((0:ℝ),unitOut B p ρ x) = (normalScale B p ρ x)⁻¹ •
          ((0:ℝ),sharp B p x (fderiv ℝ ρ x)) := Prod.ext (by simp) rfl
      rw [he,map_smul,h,smul_zero] at hn
      exact lt_irrefl _ hn
    exact hg.1.1.oblique hb.1 hw ho hu hp hv hl
      (GoodDir.near (a₀:=w) (A₀:=fun _ ↦ x) (L₁:=fun _ ↦ l) (H₁:=fun _ ↦ H)
        (V₁:=id) hB hg hb.1 continuousAt_const continuousAt_const continuousAt_const continuousAt_id)
  exact ⟨w,hg,hw⟩

end Rays

end RobustWave
