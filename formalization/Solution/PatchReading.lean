module

public import Solution.AnchorStep
public import Solution.FrameRates

/-! Sampling the weighted physical quotient in wall or bulk parameters. -/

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


namespace Depot
open Measurement

def place (U : Depot G r A) (D₀ : Mode d n) (q : ℝ × X) :=
  D₀.down U.P (U.atChart q)

def read (U : Depot G r A) (D₀ : Mode d n) (l : ℝ) (h w : ℝ × X → ℝ) (z : Site d) :=
  (D₀.frame U.P).sample l (localField U.C.p h⁻¹ z)
    (localField U.C.p (D₀.field r w)) z

def dataAt (U : Depot G r A) (D₀ : Mode d n) (l : ℝ) (h w : ℝ × X → ℝ) :=
  U.read D₀ l h w ∘ D₀.up U.P

theorem read_eq (hq : q ∈ U.P.outer) (he : D₀.flag → r q.2 = 0) (l : ℝ)
    (h w : ℝ × X → ℝ) :
    U.dataAt D₀ l h w (U.place D₀ q) = D₀.measure U.P l (h q)⁻¹ w q := by
  rw [dataAt,Function.comp_apply,place,atChart,D₀.return_coord U.P hq he,read]
  rw [show localField U.C.p h⁻¹ (coord (d:=d) U.C.p q) = (h q)⁻¹ from
    congrArg h⁻¹ (decode_coord hq.1)]
  rfl

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem sampled (D₀ : Mode d n) (hv : Q₀.Valid r A) (ht : Q₀.Test r T F)
    (hc : U.P.Coordinates T) (hl : Poly R L) (hw : Jets T 1 false H₀) :
    Sampled (T.chart (hc.source ht.thin)) 0
      (fun i ↦ U.read D₀ (L i) (Q₀.H (F i)) (H₀ i)) := by
  let hp := hc.source ht.thin
  have hg := (D₀.field_jets U.C.factor hw).chart hp
  have hh := ((hv.weight ht).inv (T.weigh ht.weighs)).chart hp
  exact (D₀.frame U.P).grades hg (Jets.parameter _ (Grade.plain hl W)) hh

theorem norm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    |‖fderiv ℝ (g ∘ f) x‖| ≤ |‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ f x‖| := by
  rw [abs_of_nonneg (norm_nonneg _),fderiv_comp _ hg hf]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (le_abs_self _)

theorem data_rates (hv : Q₀.Valid r A) (ht : Q₀.Test r T F)
    (hc : U.P.Coordinates T) (hl : Poly R L) (hw : Jets T 1 false H₀)
    {v₀ : Site n} (hL : Tendsto L₁ R.l (𝓝 v₀))
    (he : U.atChart ∘ T.atPt =ᶠ[R.l] D₀.up U.P ∘ L₁) :
    let Z := fun i ↦ U.dataAt D₀ (L i) (Q₀.H (F i)) (H₀ i)
    Poly R (fun i ↦ ‖Z i (L₁ i)‖) ∧ (∀ᶠ i in R.l, DifferentiableAt ℝ (Z i) (L₁ i)) ∧
      Poly R (fun i ↦ ‖fderiv ℝ (Z i) (L₁ i)‖) := by
  let Y₀ := fun i ↦ U.read D₀ (L i) (Q₀.H (F i)) (H₀ i)
  have hs := sampled D₀ hv ht hc hl hw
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
