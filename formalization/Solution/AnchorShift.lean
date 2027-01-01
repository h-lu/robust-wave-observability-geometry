module

public import Solution.TrialAnchor

/-! Tests of the actual quotient and weight in a patch, including the neighboring points used to control differences. -/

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


theorem Depot.center_limit (hB : Admissible B) (ht : Thin R)
    (hZ : ∀ᶠ i in R.l, Z i ∈ cylinder B (J G.top) ∧ U.Center (J₁ i) (Z i)) :
    ∃ q ∈ cylinder B (J G.top), q ∈ U.P.outer ∧ Tendsto Z R.l (𝓝 q) ∧
      Tendsto (U.atChart ∘ Z) R.l (𝓝 (U.atChart q)) := by
  obtain ⟨q,hq,hh⟩ := ht.compact (isCompact_Icc.prod hB.2.1)
    (hZ.mono fun _ hi ↦ hi.1)
  have := ht.live
  have hp : q ∈ U.P.outer := U.P.compact.isClosed.mem_of_tendsto hh
    (hZ.mono fun _ hi ↦ hi.2.outer)
  exact ⟨q,hq,hp,hh,(coord_regular (z:=q) hp.1).continuousAt.tendsto.comp hh⟩

theorem Depot.shift_track (hB : Admissible B) (hh : Passage R F J₁)
    (hg : ∀ᶠ i in R.l, (F i).Good Q₀.threshold)
    (hZ : ∀ᶠ i in R.l, Z i ∈ cylinder B (J G.top) ∧ U.Center (J₁ i) (Z i))
    (hc : CloseBy R Y (U.atChart ∘ Z)) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = U.fromChart ∘ Y ∧
      Q₀.Test r T F ∧ U.P.Coordinates T ∧ U.atChart ∘ T.atPt =ᶠ[R.l] Y ∧
      ∀ w, ∀ᶠ i in R.l, Apron G r (F i) w (T.atPt i) := by
  obtain ⟨q,hq,ho,_,ht⟩ := center_limit hB hh.thin hZ
  have ht' := (decode_regular (z:=U.atChart q) (U.P.target ho.2)).continuousAt.tendsto.comp
    (hc.tendsto ht)
  rw [show decode U.C.p (U.atChart q) = q from decode_coord ho.1] at ht'
  have he := hZ.mono fun _ hi ↦ hi.2
  have hb := fits (he.mono fun _ hi ↦ hi.inner) hc
  obtain ⟨hj,hd⟩ := shift_band hh he hc
  let W : Weight R := ⟨fun i ↦ Q₀.H (F i) (U.fromChart (Y i)),hd.mono fun i hi ↦ Q₀.pos (F i) hi⟩
  let T : Track d X W := ⟨U.fromChart ∘ Y,q,ht'⟩
  have hr : Route G T F := ⟨hj,hd⟩
  have ha := hr.apron (r:=r)
  have hq' (w : ℕ) : ∀ᶠ i in R.l, Apron G r (F i) w (T.atPt i) :=
    ha w (shift_wall ht (he.mono fun _ hi ↦ ⟨hi.outer,hi.side⟩) hb hc)
  exact ⟨W,T,rfl,⟨hr,hq,hg,hq' _,EventuallyEq.rfl⟩,
    hb.mono fun _ hi ↦ U.P.decoded hi,hb.mono fun _ hi ↦ coord_decode (U.P.target hi),hq'⟩

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Anchor.track (Q₀ : Anchor G) (hB : Admissible B) (hf : Factor B r)
    (hh : Passage R F J₁)
    (hg : ∀ᶠ i in R.l, (F i).Good Q₀.threshold)
    (hz : ∀ᶠ i in R.l, G.Active (Z i) ∧ InBand (J₁ i) (G.depth (Z i))) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ Q₀.Test r T F := by
  obtain ⟨q,hq,ht⟩ := hh.thin.compact (isCompact_Icc.prod hB.2.1) (hz.mono fun _ hi ↦ hi.1.1)
  let W : Weight R := ⟨fun i ↦ Q₀.H (F i) (Z i),hz.mono fun i hi ↦ Q₀.pos (F i) hi.1.2⟩
  let T : Track d X W := ⟨Z,q,ht⟩
  have he : Journey R F (G.level ∘ Z) := by
    apply hh.nearby
    filter_upwards [hz] with i hi
    have hl : J₁ i ≤ G.level (Z i) := hi.2.2.2.1
    have hu : G.level (Z i) ≤ J₁ i+1 := hi.2.2.2.2
    simp only [Function.comp_apply]
    exact ⟨hi.2.2.1.trans hl,by linarith [hi.2.pos],by linarith [hi.2.2.1]⟩
  exact ⟨W,T,rfl,⟨⟨he,hz.mono fun _ hi ↦ hi.1.2⟩,hq,hg,hz.mono
    fun _ hi ↦ Apron.inner G _ _ hi.1.2 (hf.nonnegative hi.1.1.2),EventuallyEq.rfl⟩⟩

end Rays

end RobustWave
