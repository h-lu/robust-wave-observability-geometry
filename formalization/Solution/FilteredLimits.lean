module

public import Solution.FilteredRenewal

/-! Transfer of validity through an update and tests along sequences that approach the wall. -/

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

namespace Anchor

def Guards (g₀ : Fuel → Prop) (Q₀ : Anchor G) (r : X → ℝ) (D : Fuel → ℝ × X → Prop) :=
  ∀ {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W} {F : ι → Fuel},
    Q₀.Checked g₀ r T F → (∀ᶠ i in R.l, G.Active (T.atPt i) ∧ D (F i) (T.atPt i)) →
      UnitAt W 0 (T.get (Q₀.score ∘ F))

theorem Steady.score (h : Q₀.Steady g₀ r A) (hB : Admissible B) (ht : Q₀.Checked g₀ r T F) :
    Jets T 0 false (Q₀.score ∘ F) :=
  (h.field ht).field.size (h.weight ht) (T.weigh ht.weighs) hB

end Anchor

namespace Kit.Renewal
variable (u₀ : V.Renewal g₀ Q₀ w) (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Steady g₀ r A)
include hB hf hv

theorem valid : u₀.next.Steady g₀ r A := by
  constructor
  · intro ι R W T F ht
    exact hv.weight (u₀.tests ht).1
  · intro ι R W T F ht
    obtain ⟨hh,he,ha⟩ := u₀.tests ht
    exact checked_approx hB hf hv hh (he.mono fun _ h ↦ h.ready) ha
      (he.mono fun _ h ↦ h.cube) (fun _ ↦ w)
  · intro ι R W T F ht
    exact hv.deep (u₀.tests ht).1
  · intro ι R W T F ht hg
    obtain ⟨hh,he,ha⟩ := u₀.tests ht
    exact checked_deep hB hf hv hh (he.mono fun _ h ↦ h.ready) ha
      (he.mono fun _ h ↦ h.cube) (fun _ ↦ w) hg

theorem controls : u₀.next.Guards g₀ r V.Target := by
  intro ι R W T F ht
  exact checked_lower hB hf hv (u₀.tests ht).1 (u₀.tests ht).2.1

end Kit.Renewal
section
omit [T2Space X]
structure TrackProbe (g₀ : Fuel → Prop) (Q₀ : Anchor G) (r : X → ℝ) (R : Scale ι)
    (F : ι → Fuel) (Z : ι → ℝ × X) (q : ℝ × X) : Prop where
  pass : Passage R F (G.height ∘ Z)
  good : ∀ᶠ i in R.l, (F i).Meets g₀ Q₀.threshold
  time : ∀ᶠ i in R.l, (Z i).1 ∈ J G.top
  depth : ∀ᶠ i in R.l, 0 < G.depth (Z i)
  wall : Rapid R (fun i ↦ r (Z i).2)
  tend : Tendsto Z R.l (𝓝 q)
  physical : q ∈ cylinder B (J G.top)

omit [IsManifold (Iₑ d) ∞ X] in
theorem make_checked (hh : Journey R F (G.level ∘ Z))
    (hg : ∀ᶠ i in R.l, (F i).Meets g₀ Q₀.threshold)
    (hd : ∀ᶠ i in R.l, 0 < G.depth (Z i)) (hw : Rapid R (fun i ↦ r (Z i).2))
    (hz : Tendsto Z R.l (𝓝 q)) (hq : q ∈ cylinder B (J G.top)) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ Q₀.Checked g₀ r T F := by
  let W : Weight R := ⟨fun i ↦ Q₀.H (F i) (Z i),hd.mono fun i hi ↦ Q₀.pos (F i) hi⟩
  let T : Track d X W := ⟨Z,q,hz⟩
  have hr : Route G T F := ⟨hh,hd⟩
  refine ⟨W,T,rfl,hr,hq,hg,hr.apron _ (hw.mono ?_),EventuallyEq.rfl⟩
  filter_upwards with i
  change |min (r (Z i).2) 0| ≤ _
  rcases le_total (r (Z i).2) 0 with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,abs_zero]
  exact abs_nonneg _

namespace TrackProbe
variable (h : TrackProbe g₀ Q₀ r R F Z q)
include h

omit [IsManifold (Iₑ d) ∞ X] in
theorem test : ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ Q₀.Checked g₀ r T F := by
  apply make_checked _ h.good h.depth h.wall h.tend h.physical
  apply h.pass.nearby
  filter_upwards [h.depth] with i hi
  have hl : G.height (Z i) ≤ G.level (Z i) := (Front.current hi).2.2.1
  have hu : G.level (Z i) ≤ G.height (Z i)+1 := (Front.current hi).2.2.2
  simp only [Function.comp_apply]
  exact ⟨(Front.level_gt hi).le,by linarith [G.height_one (Z i)],by linarith [G.height_one (Z i)]⟩

variable (hq : q ∈ U.P.inner)
include hq

theorem center : Tendsto (U.atChart ∘ Z) R.l (𝓝 (U.atChart q)) :=
  (coord_regular (z:=q) hq.1).continuousAt.tendsto.comp h.tend

theorem enters : ∀ᶠ i in R.l, Z i ∈ U.P.inner :=
  h.tend.eventually (U.P.interior.eventually_mem hq)

theorem fits (hc : CloseBy R Y (U.atChart ∘ Z)) :
    ∀ᶠ i in R.l, Y i ∈ closedBall U.C.o U.P.rad := Depot.fits (h.enters hq) hc

theorem on_wall (hc : CloseBy R Y (U.atChart ∘ Z)) :
    Rapid R (fun i ↦ r (U.fromChart (Y i)).2) := by
  have hh := hc.map (h.center hq) (g:=fun z ↦ U.C.H z.2)
    (U.C.profile.reg.comp contDiff_snd).contDiffAt
  have he : Rapid R ((fun i ↦ r (U.fromChart (Y i)).2) - fun i ↦ r (Z i).2) := by
    apply Rapid.mono hh
    filter_upwards [h.enters hq,h.fits hq hc] with i hi hi'
    simp only [Pi.sub_apply,Function.comp_apply,Depot.atChart,Real.dist_eq,abs_abs,
      Depot.factor_local hi',U.P.factor_eq (U.P.inner_outer hi),le_refl]
  simpa only [sub_add_cancel] using he.add h.wall

end TrackProbe
end
namespace TrackProbe
variable (h : TrackProbe g₀ Q₀ r R F Z q) (hq : q ∈ U.P.inner)
include h hq

omit [T2Space X] in
theorem close_band (hc : CloseBy R Y (U.atChart ∘ Z)) :
    ∀ᶠ i in R.l, 0 < G.depth (U.fromChart (Y i)) ∧
      G.height (Z i) ≤ 2*G.level (U.fromChart (Y i)) ∧
      G.level (U.fromChart (Y i)) ≤ 4*G.height (Z i) := by
  have hl := ((h.pass.journey.band.mul (Poly.const R U.L)).mul_rapid hc).limit
  filter_upwards [h.enters hq,h.fits hq hc,h.depth,
    hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hu hd hv
  apply (Front.current hd).comparable
  have hx := mul_le_mul_of_nonneg_left (U.lip _ (U.P.decoded hu) _ (U.P.inner_outer hi))
    (Front.current hd).pos.le
  rw [coord_decode (U.P.target hu)] at hx
  exact hx.trans (by rw [←mul_assoc]; exact hv.le)

omit [T2Space X] in
theorem nearby_test (hc : CloseBy R Y (U.atChart ∘ Z)) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = U.fromChart ∘ Y ∧ Q₀.Checked g₀ r T F ∧
      U.P.Coordinates T ∧ U.atChart ∘ T.atPt =ᶠ[R.l] Y := by
  have hd := h.close_band hq hc
  have hh : Journey R F (G.level ∘ U.fromChart ∘ Y) := h.pass.nearby (hd.mono fun i hi ↦
    ⟨(Front.level_gt hi.1).le,by simp only [Function.comp_apply]; linarith [hi.2.1,Front.level_gt hi.1],
      hi.2.2⟩)
  have ht := (decode_regular (z:=U.atChart q) (U.P.target (U.P.inner_outer hq).2)).continuousAt.tendsto.comp
    (hc.tendsto (h.center hq))
  rw [show decode U.C.p (U.atChart q) = q from decode_coord hq.1] at ht
  obtain ⟨W,T,he,hT⟩ := make_checked hh h.good (hd.mono fun _ hi ↦ hi.1) (h.on_wall hq hc)
    ht h.physical
  refine ⟨W,T,he,hT,?_,?_⟩
  · unfold Scene.Panel.Coordinates; rw [he]
    exact (h.fits hq hc).mono fun _ hi ↦ U.P.decoded hi
  rw [he]
  exact (h.fits hq hc).mono fun _ hi ↦ coord_decode (U.P.target hi)

theorem differential (hB : Admissible B) (hv : Q₀.Steady g₀ r A)
    (hc : CloseBy R Y (U.atChart ∘ Z)) :
    let H := fun i ↦ localField U.C.p (Q₀.score (F i))
    (∀ᶠ i in R.l, DifferentiableAt ℝ (H i) (Y i)) ∧
      Poly R (fun i ↦ ‖fderiv ℝ (H i) (Y i)‖) := by
  obtain ⟨W,T,_,ht,ho,he⟩ := h.nearby_test hq hc
  have hh := (hv.score hB ht).chart (ho.source h.pass.thin)
  constructor
  · filter_upwards [he,hh.reg] with i hi hi'
    rw [←hi]
    exact (flat_local hi').differentiableAt (by simp)
  have hd := (der_bound hh).poly
  rw [normalized_zero] at hd
  exact hd.congr (he.mono fun i hi ↦ congrArg
    (fun z ↦ ‖fderiv ℝ (localField U.C.p (Q₀.score (F i))) z‖) hi)

def foot (U : Depot G r A) (z : Site d) : Site d :=
  (z.1,(U.P.V.up (U.P.V.down z)).2)

omit [T2Space X] in
theorem feet :
    CloseBy R (foot U ∘ U.atChart ∘ Z) (U.atChart ∘ Z) ∧
      ∀ᶠ i in R.l, fixed U.C.H (foot U (U.atChart (Z i))) = 0 := by
  have hh : ∀ᶠ i in R.l, fixed U.C.H (foot U (U.atChart (Z i))) = 0 ∧
      dist (foot U (U.atChart (Z i))) (U.atChart (Z i)) ≤ U.P.V.M * |r (Z i).2| := by
    filter_upwards [h.enters hq,h.wall.limit.abs.eventually_lt_const
      (show |(0:ℝ)| < U.P.V.M⁻¹ by rw [abs_zero]; exact inv_pos.mpr U.P.V.pos)] with i hi he
    have hu := U.P.inner_outer hi
    have hf : fixed U.C.H (U.atChart (Z i)) = r (Z i).2 := U.P.factor_eq hu
    obtain ⟨_,hv,hd⟩ := (U.P.smooth (U.atChart (Z i)) hu.2).project (by rw [hf]; exact he.le)
    refine ⟨hv,?_⟩
    rw [←hf]
    apply le_trans _ hd
    rw [foot,Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_le_max dist_nonneg le_rfl
  refine ⟨?_,hh.mono fun _ hi ↦ hi.1⟩
  apply ((Poly.const R U.P.V.M).mul_rapid h.wall).mono
  filter_upwards [hh] with i hi
  rw [abs_of_nonneg dist_nonneg,Pi.mul_apply,abs_mul,abs_of_pos U.P.V.pos]
  exact hi.2

omit [T2Space X] in
theorem foot_active :
    let Y := foot U ∘ U.atChart ∘ Z
    ∀ᶠ i in R.l, G.Active (U.fromChart (Y i)) ∧ r (U.fromChart (Y i)).2 = 0 := by
  obtain ⟨hc,he⟩ := h.feet hq
  filter_upwards [he,h.fits hq hc,h.close_band hq hc,h.time] with i hi hu hd ht
  have hh := (Depot.factor_local hu).symm.trans hi
  exact ⟨⟨⟨ht,by by_contra hn; exact (U.C.factor.outer _ hn).ne hh⟩,hd.1⟩,hh⟩

theorem score_shift (hB : Admissible B) (hv : Q₀.Steady g₀ r A) :
    let Y := foot U ∘ U.atChart ∘ Z
    Rapid R ((fun i ↦ Q₀.score (F i) (Z i)) -
      (fun i ↦ Q₀.score (F i) (U.fromChart (Y i)))) := by
  have hh := (h.feet hq).1.family (H₁:=fun i ↦ localField U.C.p (Q₀.score (F i)))
    h.pass.thin (fun _ hz ↦ h.differential hq hB hv hz)
  apply Rapid.mono hh.symm
  filter_upwards [h.enters hq] with i hi
  simp only [Pi.sub_apply,Function.comp_apply,Depot.atChart,Depot.fromChart,Real.dist_eq,abs_abs,
    show localField U.C.p (Q₀.score (F i)) (coord (d:=d) U.C.p (Z i)) =
      Q₀.score (F i) (Z i) from congrArg _ (decode_coord hi.1)]
  exact le_rfl

end TrackProbe

end Rays

end RobustWave
