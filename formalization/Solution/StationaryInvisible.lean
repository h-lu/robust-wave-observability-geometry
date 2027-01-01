module

public import Solution.ShiftMass
public import Solution.StationaryFront
public import Solution.WallFactor
public import Solution.WitnessAssembly

/-! Static witnesses yield massive invisible waves on all compact subsets to be avoided. -/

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

variable [SecondCountableTopology X] [BorelSpace X]

theorem localizes (hB : Admissible B) (hw : WeakWall B) (hb : 0 < b)
    {H : Set (ℝ × X)} (hf : Stays B b H) : Localizes B b H := by
  intro Z hz hZ k
  obtain ⟨⟨t,x⟩,hx,ht⟩ := hf.middle
  change t = 0 at ht
  subst t
  obtain ⟨G⟩ := stationary_front hB hw hb hf hx hz.isClosed.isOpen_compl
    (fun _ h hh ↦ Set.disjoint_left.mp hZ h hh)
  obtain ⟨r,hr⟩ := factor_exists hB
  cases d with
  | zero => exact (by have := hB.1; omega : False).elim
  | succ d =>
    exact Recovery.Compass.Plan.massive G hB hr hb (hf.hidden hx).2
      (Set.disjoint_left.mpr fun _ ha hb ↦ ha hb) k

theorem stationary_construction : StationaryConstruction := by
  intro d X _ _ _ _ _ _ _ B hB hw b hb F hf
  exact localizes hB hw hb hf

end Rays

end RobustWave
