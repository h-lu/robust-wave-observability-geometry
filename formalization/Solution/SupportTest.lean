module

public import Solution.ChargeTrials

/-! A smooth test at one active zero. Its sign alone suffices for local support. -/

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


def Touched (B : Body d X) (up : Prop) (E : Set (ℝ × X)) (y : ℝ × X) :=
  ∃ (p : X) (f : Site d → ℝ), y.2 ∈ (chartAt (Vec d) p).source ∧
    f (coord p y) = 0 ∧ Slants B p up f (coord p y) ∧
    ∀ᶠ z in 𝓝 (coord p y), f z < 0 → decode p z ∈ E

theorem Tile.paid (hs : y₁.2 ∈ (chartAt (Vec d) H₀.p).source)
    (α : Sample d X) (Φ : (ℝ × X) × (ℝ × X) → ℝ) (t h : ℝ) :
    charge B H₀.p (coord H₀.p α.1) (H₀.directV α) (H₀.localCost Φ) h
      id (fun _ ↦ coord H₀.p y₁) t = - H₀.trial Φ h α t y₁ := by
  change Φ (decode H₀.p (H₀.raw α t),decode (d:=d) H₀.p (coord H₀.p y₁)) -
    gain h t = -(gain h t - _)
  rw [decode_coord hs,neg_sub]

theorem Tile.touch (hk : H₀ ∈ P.tiles) (ha : α ∈ H₀.kept g b h T) (ht : t ∈ Ioo (-h) h)
    (hc : H₀.supportsTest up Φ ((h,t),α,y₁))
    (he : H₀.trial Φ h α t y₁ = 0) (hn : ¬ coversAt P g b h T Φ (Ioi 0) y₁) :
    Touched B up {y | coversAt P g b h T Φ (Ioi 0) y} y₁ := by
  let z := coord (d:=d) H₀.p y₁
  let j := (coord (d:=d) H₀.p α.1,z)
  let v := H₀.directV α
  let φ := H₀.localCost Φ
  have hs : y₁.2 ∈ (chartAt (Vec d) H₀.p).source := hc.1
  have hm : IsLocalMin (charge B H₀.p j.1 v φ h id (fun _ ↦ j.2)) t := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs'
    change charge B H₀.p _ _ _ h id (fun _ ↦ coord H₀.p y₁) t ≤
      charge B H₀.p _ _ _ h id (fun _ ↦ coord H₀.p y₁) s
    dsimp only [j,v,φ,z]
    rw [paid hs α Φ t h,paid hs α Φ s h,he]
    exact neg_le_neg (le_of_not_gt fun ht' ↦ hn ⟨_,hk,_,ha,s,Ioo_subset_Icc_self hs',ht'⟩)
  obtain ⟨c,hh⟩ := CanCharge.slant (j:=j) (φ:=φ) (v:=v) hc.2.1 hc.2.2 hm
  refine ⟨H₀.p,branch B H₀.p j.1 v φ h t z.1 c,hs,?_,hh,?_⟩
  · have hh' := paid hs α Φ t h
    rw [he,neg_zero] at hh'
    simp only [branch,charge,alongArc,id_eq,slide,z,sub_self,mul_zero,add_zero]
    exact hh'
  have hσ : Continuous (slide z.1 t c (d:=d)) := by unfold slide; fun_prop
  have ht' : slide z.1 t c z ∈ Ioo (-h) h := by simpa [slide]
  filter_upwards [hσ.continuousAt.eventually (isOpen_Ioo.eventually_mem ht')] with x hx
  intro hneg
  exact ⟨_,hk,_,ha,_,Ioo_subset_Icc_self hx,sub_pos.mpr (sub_neg.mp hneg)⟩

end Rays

end RobustWave
