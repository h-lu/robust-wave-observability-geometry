module

public import Solution.VanishingJets

/-! Rapid intrinsic decay at the interface and throughout the active region. -/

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
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

variable {g₀ : Fuel → Prop}
namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

theorem inactive (hf : Q₀.Fades) (ht : a < G.top)
    (ha : ∀ᶠ i in R.l, S.Arranged (F i))
    (hz : ∀ᶠ i in R.l, T.atPt i ∈ cylinder B (J a))
    (hd : ∀ᶠ i in R.l, G.depth (T.atPt i) ≤ 0) :
    Jets T 0 true (S.shift ∘ F) := by
  let p := T.limit.2
  have hx := mem_chart_source (Vec d) p
  apply Jets.unChart (hp:=hx)
  apply Covariant.at_flat
  · filter_upwards [ha,hz,T.source] with i hi hz' hv
    have hp : (coord (d:=d) p (T.atPt i)).2 ∈ (chartAt (Vec d) p).target :=
      (chartAt _ _).map_source hv
    have hq : decode p (coord (d:=d) p (T.atPt i)) ∈ S.strip := by
      rw [decode_coord hv]
      exact S.contains ht hz'
    filter_upwards [target_near hp,(decode_regular hp).continuousAt.eventually
      (S.open_strip.eventually_mem hq)] with y hy hy'
    exact (S.patch_reg hi hf hy' (Or.inr rfl)).comp y (decode_regular hy)
  filter_upwards [ha,hz,hd,T.source] with i hi hz' hd' hv
  have hp : (coord (d:=d) p (T.atPt i)).2 ∈ (chartAt (Vec d) p).target :=
    (chartAt _ _).map_source hv
  exact (S.edge_chart hi hf hp (by rw [decode_coord hv]; exact S.contains ht hz')
    (Or.inr rfl)).2 (by rw [decode_coord hv]; exact hd')

theorem active (ht : a < G.top) (hh : Passage R F (G.height ∘ Z))
    (ha : ∀ᶠ i in R.l, S.Arranged (F i))
    (hz : ∀ᶠ i in R.l, Z i ∈ cylinder B (J a))
    (hd : ∀ᶠ i in R.l, 0 < G.depth (Z i)) (hq : Tendsto Z R.l (𝓝 q)) (n : ℕ) :
    ∀ᶠ i in R.l, jetSize B (S.shift (F i)) n (Z i).1 (Z i).2 ≤ (R.ρ i)⁻¹ := by
  have hzone : ∀ᶠ i in R.l, S.zone (F i) (Z i) := by
    filter_upwards [hz,hd] with i hi he
    exact S.includes ⟨⟨Icc_subset_Icc (neg_le_neg ht.le) ht.le hi.1,hi.2⟩,he⟩ (F i)
  have hg := ha.mono fun _ hi ↦ hi.1
  obtain ⟨W,T,he,_,hT⟩ := S.track hh hg hzone hq
  have h := S.input hT hg (by rw [he]; exact hzone)
  have hk : Jets T 0 true (S.shift ∘ F) := by
    apply h.potential.congr
    rw [Track.agrees,he]
    filter_upwards [hz,hd] with i hi hi'
    exact (S.patched_eq (F i) (S.rawShift (F i)) hi' hi.2).symm
  rw [←he]
  exact Covariant.tensor_bound S.body hk n

end Corridor

end Rays

end RobustWave
