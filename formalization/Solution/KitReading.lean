module

public import Solution.PatchReading

/-! The affine coefficient family as a map on wall or bulk parameters. Near an eligible point the sample is evaluated inside the chart. -/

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


namespace Kit
variable (V : Kit G r A n)

def length (p₀ : Fuel) (j : ℕ) := ((p₀.width V.w (bandNo j))^24)⁻¹

def data (Q₀ : Anchor G) (U : Depot G r A) (p₀ : Fuel) (e j : ℕ) (y : Coeff G r A) :=
  U.dataAt V.mode (V.length p₀ j) (Q₀.H p₀) (V.trial Q₀ p₀ e y)

def readings (Q₀ : Anchor G) (U : Depot G r A) (p₀ : Fuel) (e j : ℕ) (v : Site n)
    (y : Coeff G r A) :=
  Select.reading (V.data Q₀ U p₀ e j y v)

def Eligible (U : Depot G r A) (p₀ : Fuel) (j : ℕ) (q : ℝ × X) :=
  q ∈ cylinder B (J G.top) ∧ U.Window V.mode p₀ V.m (bandNo j) q

theorem length_le (p₀ : Fuel) (j : ℕ) : |V.length p₀ j| ≤ 1 := by
  have hk : 1 ≤ p₀.width V.w (bandNo j) := one_le_pow₀ (p₀.scale_one (bandNo_one _))
  rw [length,abs_of_pos (inv_pos.mpr (pow_pos (zero_lt_one.trans_le hk) _))]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hk)

variable {V}

theorem Eligible.data (hq : V.Eligible U p₀ j q) (Q₀ : Anchor G) (e : ℕ) (y : Coeff G r A) :
    V.data Q₀ U p₀ e j y (U.place V.mode q) =
      V.mode.measure U.P (V.length p₀ j) ((Q₀.H p₀ q)⁻¹) (V.trial Q₀ p₀ e y) q :=
  Depot.read_eq hq.2.1.outer hq.2.2.1 _ _ _

structure Survey (V : Kit G r A n) (Q₀ : Anchor G) (U : Depot G r A) (R : Scale ι)
    (F : ι → Fuel) (t₁ : ι → ℕ) (Z : ι → ℝ × X) : Prop where
  pass : Passage R F (bandNo ∘ t₁)
  ready : ∀ᶠ i in R.l, V.deck.Ready (F i)
  good : ∀ᶠ i in R.l, (F i).Good Q₀.threshold
  eligible : ∀ᶠ i in R.l, V.Eligible U (F i) (t₁ i) (Z i)

namespace Survey
variable {e₀ : ℕ} (h : V.Survey Q₀ U R F t₁ Z)
include h

theorem track (hB : Admissible B) : ∃ W : Weight R, ∃ T : Track d X W,
    T.atPt = Z ∧ Q₀.Test r T F :=
  Q₀.track hB U.C.factor h.pass h.good (h.eligible.mono fun _ hi ↦
    ⟨⟨hi.1,hi.2.1.band.1⟩,hi.2.1.band⟩)

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem lifted (hB : Admissible B)
    (hc : CloseBy R L₁ (U.place V.mode ∘ Z)) :
    (∃ v, Tendsto L₁ R.l (𝓝 v)) ∧
    CloseBy R (V.mode.up U.P ∘ L₁) (U.atChart ∘ Z) := by
  have he : ∀ᶠ i in R.l, Z i ∈ cylinder B (J G.top) ∧ U.Center (bandNo (t₁ i)) (Z i) := h.eligible.mono fun _ hi ↦ ⟨hi.1,hi.2.1⟩
  obtain ⟨q,_,_,_,ht⟩ := Depot.center_limit hB h.pass.thin he
  have hl : Tendsto (U.place V.mode ∘ Z) R.l (𝓝 (U.place V.mode q)) :=
    (V.mode.down_reg U.P).continuous.continuousAt.tendsto.comp ht
  refine ⟨⟨_,hc.tendsto hl⟩,Rapid.congr (hc.map hl (V.mode.up_reg U.P).contDiffAt) ?_⟩
  filter_upwards [h.eligible] with i hi
  exact congrArg (dist (V.mode.up U.P (L₁ i))) (V.mode.return_coord U.P hi.2.1.outer hi.2.2.1)

end Survey
end Kit

end Rays

end RobustWave
