module

public import Solution.DepotEstimate
public import Solution.ChannelRates

/-! Reduction to a fixed patch along an ultrafilter, with moving band numbers and moving labels. -/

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
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

namespace Kit
variable (V : Kit G r A n) {U : Depot G r A} {F : ι → Fuel} {Z : ι → ℝ × X} {a₀ : ℕ}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
  {t₀ : ℕ} {x₀ : Key G r A} {u₁ : Coeff G r A}
open Packet
variable {t₁ : ι → ℕ} {Y : ι → Key G r A} {B₀ : ι → ℕ} {c₀ : Bool}
  {U₀ : ι → Coeff G r A}


variable {V}

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem fixed_chart (ht : Thin R) (hy : ∀ᶠ i in R.l, Y i ∈ V.keys (F i) (t₁ i)) :
    ∃ U ∈ V.deck.s, ∀ᶠ i in R.l, (Y i).1 = U := by
  have he : ∀ᶠ i in R.l, ∃ U : V.deck.s, (Y i).1 = U.val := by
    filter_upwards [hy] with i hi
    exact ⟨⟨_,(V.mem_keys.mp hi).1⟩,rfl⟩
  obtain ⟨u,hu⟩ := ht.pick he
  obtain ⟨a,ha⟩ := ht.constant u
  exact ⟨a.val,a.property,(hu.and ha).mono fun _ hi ↦ hi.1.trans (congrArg Subtype.val hi.2)⟩

variable (ht : Route G T F)
  (hr : ∀ᶠ i in R.l, V.deck.Ready (F i))
  (hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i))
  (hg : Grade W 1 c (fun i ↦ G.side (F i).l (T.atPt i)))
  (ha : c₀ = true → Tendsto B₀ R.l atTop)
include ht hr hp hg ha

theorem atom_approx (hB : Admissible B)
    (hy : ∀ᶠ i in R.l, Y i ∈ V.keys (F i) (t₁ i)) :
    ApproxField B (fixed r) T (c₀ || c) (fun i ↦ A.atMass (F i).N)
      (fun i ↦ V.atom (F i) (B₀ i) (Y i)) := by
  obtain ⟨U,hU,hu⟩ := fixed_chart ht.thin hy
  let J₁ := fun i ↦ bandNo (Y i).2.1
  let Z := fun i ↦ (Y i).2.2.1
  let I := fun i ↦ (Y i).2.2.2
  have he : ∀ᶠ i in R.l, U.Center (J₁ i) (Z i) := by
    filter_upwards [hy,hu] with i hi hi'
    rw [←hi']
    exact ((Y i).1.mesh_window (V.mem_keys.mp hi).2.2).1
  have hh : ∀ᶠ i in R.l, U.Room (F i).μ := hr.mono fun _ hi ↦ hi _ hU
  rcases ht.thin.split (fun i ↦ U.Live (F i) V.w (J₁ i) (Z i) V.mode.flag (I i)
      (T.atPt i)) with hl|hl
  · have h : U.Line T F V.w J₁ Z V.mode.flag I := ⟨ht,V.order,hh,he,hl,hp⟩
    apply (h.approximate hB hg ha).congr
    filter_upwards [hu] with i hi
    apply EventuallyEq.of_eq
    rw [atom,hi]
  apply ApproxField.off
  filter_upwards [hu,hl] with i hi hl'
  have hz := not_not.mp hl'
  rw [atom,hi]
  filter_upwards [hz] with q hq
  exact (congrArg (fun z ↦ amplitude G (F i) (B₀ i) (J₁ i) (Z i) * z) hq).trans (mul_zero _)


end Kit

end Rays

end RobustWave
