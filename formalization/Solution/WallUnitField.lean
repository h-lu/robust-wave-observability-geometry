module

public import Solution.WallDirection

/-! Normalizing the wall tangent leaves its prescribed acceleration unchanged at the center. -/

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


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Boundary.unit_field (hb : Boundary B p ρ x)
    (hu : gForm B p x v v = 1) (hv : fderiv ℝ ρ x v = 0) :
    ∃ V : Vec d → Vec d, V x = v ∧
      (∀ᶠ y in 𝓝 x, SmAt V y ∧ fderiv ℝ ρ y (V y) = 0 ∧ gForm B p y (V y) (V y)=1) ∧
      fderiv ℝ V x v = -gamma B p x v v -
        (spaceHess B p x ρ v v / fderiv ℝ ρ x (unitOut B p ρ x)) • unitOut B p ρ x := by
  obtain ⟨U,he,hs,hd⟩ := hb.tangent_jet hu hv
  let V := fun y ↦ toUnit B p y (U y)
  let Q := fun y ↦ gForm B p y (U y) (U y)
  have hx : Q x = 1 := by rwa [show Q x = gForm B p x (U x) (U x) from rfl,he]
  have hq : ∀ᶠ y in 𝓝 x, SmAt Q y := by
    filter_upwards [hs,(chartAt _ p).open_target.eventually_mem hb.1] with y hy ht
    exact ((hB.form_smooth ht).clm_apply hy.1).clm_apply hy.1
  have hp : ∀ᶠ y in 𝓝 x, SmAt V y ∧ fderiv ℝ ρ y (V y) = 0 ∧ gForm B p y (V y) (V y) = 1 := by
    filter_upwards [hs,hq,(chartAt _ p).open_target.eventually_mem hb.1,
      hq.self_of_nhds.continuousAt.eventually (lt_mem_nhds (show 0<Q x by rw [hx]; norm_num))]
      with y hy hq' ht hpos
    have hn : U y ≠ 0 := by intro h; simp [Q,h] at hpos
    refine ⟨(((hq'.sqrt (ne_of_gt hpos)).inv (Real.sqrt_pos.mpr hpos).ne').smul hy.1),
      ?_,toUnit_unit B ht hn⟩
    simp [V,toUnit,hy.2]
  refine ⟨V,by simp [V,toUnit,he,hu],hp,?_⟩
  have hn : gForm B p x (unitOut B p ρ x) v = 0 := by
    change gForm B p x ((normalScale B p ρ x)⁻¹ • sharp B p x (fderiv ℝ ρ x)) v = _
    rw [map_smul,smul_apply,sharp_apply B hb.1,hv,smul_zero]
  have ht := along hs.self_of_nhds.1 v
  have hq' : HasDerivAt (fun t : ℝ ↦ Q (x+t • v)) 0 0 := by
    have hh := pairing_rate (p:=p) hB (affine_rate x v) ht ht (by simpa using hb.1)
    simpa [Q,he,hd,sub_eq_add_neg,←add_assoc,hn,gForm_symm B p x v (unitOut B p ρ x)] using hh
  have hr := (hq'.sqrt (by simp [hx])).inv (by simp [hx])
  have ha := (along hp.self_of_nhds.1 v).unique (hr.smul ht)
  simpa [hx,hd] using ha

end Rays

end RobustWave
