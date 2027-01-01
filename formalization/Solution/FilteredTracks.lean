module

public import Solution.FilteredSeed

/-! Tracks and rapidly displaced tracks with a common admissible parameter set. -/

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
theorem Depot.shift_checked (hB : Admissible B) (hh : Passage R F J₁)
    (hg : ∀ᶠ i in R.l, (F i).Meets g₀ Q₀.threshold)
    (hZ : ∀ᶠ i in R.l, Z i ∈ cylinder B (J G.top) ∧ U.Center (J₁ i) (Z i))
    (hc : CloseBy R Y (U.atChart ∘ Z)) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = U.fromChart ∘ Y ∧
      Q₀.Checked g₀ r T F ∧ U.P.Coordinates T ∧ U.atChart ∘ T.atPt =ᶠ[R.l] Y ∧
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
theorem Anchor.checked_track (Q₀ : Anchor G) (hB : Admissible B) (hf : Factor B r)
    (hh : Passage R F J₁)
    (hg : ∀ᶠ i in R.l, (F i).Meets g₀ Q₀.threshold)
    (hz : ∀ᶠ i in R.l, G.Active (Z i) ∧ InBand (J₁ i) (G.depth (Z i))) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ Q₀.Checked g₀ r T F := by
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

namespace Kit
variable (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Steady g₀ r A)
  (ht : Q₀.Checked g₀ r T F) (hr : ∀ᶠ i in R.l, V.deck.Ready (F i))
  (hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i))
  (hu : ∀ᶠ i in R.l, u i ∈ Select.cube (Key G r A))
include hB hf hv ht hr hp hu

theorem checked_approx (t₁ : ι → ℕ) :
    ApproxField B (fixed r) T false (fun i ↦ A.atMass (F i).N)
      (fun i ↦ V.trial Q₀ (F i) (t₁ i) (u i)) :=
  (hv.field ht).add (base_estimate (B₀:=t₁) hB hf ht.toRoute hr hp ht.side hu)
    (Local.of_reg hf.fixed_reg)

theorem checked_preserve (hg : UnitAt W 0 (T.get (Q₀.score ∘ F)))
    (ha : Tendsto t₁ R.l atTop ∨ Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))) :
    UnitAt W 0 (T.get fun i ↦ V.gain Q₀ (F i) (t₁ i) (u i)) := by
  apply stable_four (H:=fun i ↦ V.trial Q₀ (F i) (t₁ i) (u i))
    (hv.field ht).field _ (hv.weight ht) (T.weigh ht.weighs) hB hg
  rw [show (fun i ↦ V.trial Q₀ (F i) (t₁ i) (u i)) - (Q₀.field ∘ F) =
      (fun i ↦ V.waves (F i) (t₁ i) (u i)) by funext i; exact add_sub_cancel_left ..]
  rcases ha with ha|ha
  · exact (estimate (B₀:=t₁) (c₀:=true) hB hf ht.toRoute hr hp ht.side (fun _ ↦ ha) hu).field
  exact (base_estimate (B₀:=t₁) hB hf ht.toRoute hr hp ha hu).field

theorem checked_deep (t₁ : ι → ℕ) (hg : Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))) :
    UnitAt W 0 (T.get fun i ↦ V.gain Q₀ (F i) (t₁ i) (u i)) :=
  checked_preserve hB hf hv ht hr hp hu (hv.core ht hg) (.inr hg)

end Kit

namespace Depot
open Measurement
theorem checked_sampled (D₀ : Mode d n) (hv : Q₀.Steady g₀ r A) (ht : Q₀.Checked g₀ r T F)
    (hc : U.P.Coordinates T) (hl : Poly R L) (hw : Jets T 1 false H₀) :
    Sampled (T.chart (hc.source ht.thin)) 0
      (fun i ↦ U.read D₀ (L i) (Q₀.H (F i)) (H₀ i)) := by
  let hp := hc.source ht.thin
  have hg := (D₀.field_jets U.C.factor hw).chart hp
  have hh := ((hv.weight ht).inv (T.weigh ht.weighs)).chart hp
  exact (D₀.frame U.P).grades hg (Jets.parameter _ (Grade.plain hl W)) hh
theorem checked_data_rates (hv : Q₀.Steady g₀ r A) (ht : Q₀.Checked g₀ r T F)
    (hc : U.P.Coordinates T) (hl : Poly R L) (hw : Jets T 1 false H₀)
    {v₀ : Site n} (hL : Tendsto L₁ R.l (𝓝 v₀))
    (he : U.atChart ∘ T.atPt =ᶠ[R.l] D₀.up U.P ∘ L₁) :
    let Z := fun i ↦ U.dataAt D₀ (L i) (Q₀.H (F i)) (H₀ i)
    Poly R (fun i ↦ ‖Z i (L₁ i)‖) ∧ (∀ᶠ i in R.l, DifferentiableAt ℝ (Z i) (L₁ i)) ∧
      Poly R (fun i ↦ ‖fderiv ℝ (Z i) (L₁ i)‖) := by
  let Y₀ := fun i ↦ U.read D₀ (L i) (Q₀.H (F i)) (H₀ i)
  have hs := checked_sampled D₀ hv ht hc hl hw
  have hg : Poly R (fun i ↦ ‖Y₀ i (U.atChart (T.atPt i))‖) := by
    simpa only [normalized_zero] using! hs.value.poly
  have hd : Poly R (fun i ↦ ‖fderiv ℝ (Y₀ i) (U.atChart (T.atPt i))‖) := by
    simpa only [normalized_zero] using! hs.derivative.poly
  have hu := (D₀.up_reg U.P).differentiable (by simp)
  have hh := Poly.lim ((D₀.up_reg U.P).continuous_fderiv (by simp) |>.norm |>.continuousAt
    |>.tendsto |>.comp hL)
  have hr : ∀ᶠ i in R.l, DifferentiableAt ℝ (Y₀ i) (D₀.up U.P (L₁ i)) := by
    filter_upwards [he,hs.reg] with i hi hj
    rw [←show U.atChart (T.atPt i) = D₀.up U.P (L₁ i) from hi]
    exact hj.differentiableAt (by simp)
  refine ⟨hg.congr ?_,hr.mono (fun i hi ↦ hi.comp (L₁ i) (hu _)),(hd.mul hh).mono ?_⟩
  · exact he.mono fun i hi ↦ congrArg (fun x ↦ ‖Y₀ i x‖) hi
  filter_upwards [hr,he] with i hi he'
  change |‖fderiv ℝ (Y₀ i ∘ D₀.up U.P) (L₁ i)‖| ≤
    |‖fderiv ℝ (Y₀ i) (U.atChart (T.atPt i))‖ * ‖fderiv ℝ (D₀.up U.P) (L₁ i)‖|
  rw [show U.atChart (T.atPt i) = D₀.up U.P (L₁ i) from he']
  exact norm_comp hi (hu _)

end Depot

end Rays

end RobustWave
