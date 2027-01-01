module

public import Solution.BoundaryProbe

/-! All rapidly displaced points have the same limit and admit the weighted estimates of the trial problem. -/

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


namespace BoundaryProbe
variable (h : BoundaryProbe Q₀ r R F Z q) (hq : q ∈ U.P.inner)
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
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = U.fromChart ∘ Y ∧ Q₀.Test r T F ∧
      U.P.Coordinates T ∧ U.atChart ∘ T.atPt =ᶠ[R.l] Y := by
  have hd := h.close_band hq hc
  have hh : Journey R F (G.level ∘ U.fromChart ∘ Y) := h.pass.nearby (hd.mono fun i hi ↦
    ⟨(Front.level_gt hi.1).le,by simp only [Function.comp_apply]; linarith [hi.2.1,Front.level_gt hi.1],
      hi.2.2⟩)
  have ht := (decode_regular (z:=U.atChart q) (U.P.target (U.P.inner_outer hq).2)).continuousAt.tendsto.comp
    (hc.tendsto (h.center hq))
  rw [show decode U.C.p (U.atChart q) = q from decode_coord hq.1] at ht
  obtain ⟨W,T,he,hT⟩ := make_test hh h.good (hd.mono fun _ hi ↦ hi.1) (h.on_wall hq hc)
    ht h.physical
  refine ⟨W,T,he,hT,?_,?_⟩
  · unfold Scene.Panel.Coordinates; rw [he]
    exact (h.fits hq hc).mono fun _ hi ↦ U.P.decoded hi
  rw [he]
  exact (h.fits hq hc).mono fun _ hi ↦ coord_decode (U.P.target hi)

theorem differential (hB : Admissible B) (hv : Q₀.Valid r A)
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

end BoundaryProbe

end Rays

end RobustWave
