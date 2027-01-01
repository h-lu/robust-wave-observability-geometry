module

public import Solution.DepotHit

/-! A finite family of charts and a countable sequence of finite meshes. A key remembers the chart, the band, the center and the real column. -/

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


structure Kit (G : Front B b E o stat) (r : X → ℝ) (A : MassLaw d X) (n : ℕ) where
  deck : Deck G r A
  mode : Mode d n
  m : ℕ
  w : ℕ
  order : 4 ≤ w
  apart : m+1 ≤ w

def Deck.wall (D : Deck G r A) : Kit G r A (d-1) := ⟨D,.wall,0,4,le_rfl,by decide⟩
def Deck.bulk (D : Deck G r A) (m : ℕ) : Kit G r A d :=
  ⟨D,.bulk,m,m+4,by omega,by omega⟩

namespace Deck
variable (D : Deck G r A)
def Ready (p : Fuel) := ∀ U ∈ D.s, U.Room p.μ
theorem ready : ∀ᶠ μ in atTop, ∀ U ∈ D.s, U.Room μ :=
  D.s.finite_toSet.eventually_all.mpr fun U _ ↦ U.room

theorem threshold : ∃ m, ∀ p : Fuel, p.Good m → D.Ready p := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 D.ready
  obtain ⟨m,hm⟩ := exists_nat_ge b
  exact ⟨m,fun _ h ↦ hb _ (hm.trans h.1)⟩
end Deck

abbrev Key (G : Front B b E o stat) (r : X → ℝ) (A : MassLaw d X) :=
  Depot G r A × ℕ × (ℝ × X) × ColumnIndex d
abbrev Coeff (G : Front B b E o stat) (r : X → ℝ) (A : MassLaw d X) := Key G r A → ℝ

namespace Kit
variable (V : Kit G r A n) {U : Depot G r A} {F : ι → Fuel} {Z : ι → ℝ × X} {a₀ : ℕ}

def row (p₀ : Fuel) (U : Depot G r A) (j : ℕ) : Finset (Key G r A) :=
  {U} ×ˢ {j} ×ˢ U.mesh V.mode p₀ V.m V.w j ×ˢ Finset.univ

def block (p₀ : Fuel) (m : ℕ) (U : Depot G r A) :=
  (Finset.range m).biUnion (V.row p₀ U)

def keys (p₀ : Fuel) (m : ℕ) := V.deck.s.biUnion (V.block p₀ m)
def cutoff (G : Front B b E o stat) (q : ℝ × X) := ⌈4*G.level q⌉₊

theorem mem_keys {x : Key G r A} :
    x ∈ V.keys p₀ m ↔ x.1 ∈ V.deck.s ∧ x.2.1 < m ∧
      x.2.2.1 ∈ x.1.mesh V.mode p₀ V.m V.w x.2.1 := by
  constructor
  · intro hx
    obtain ⟨u,hu,hh⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨he,hh⟩ := Finset.mem_product.mp hm
    obtain ⟨he',hh⟩ := Finset.mem_product.mp hh
    obtain rfl := Finset.mem_singleton.mp he
    obtain rfl := Finset.mem_singleton.mp he'
    exact ⟨hu,Finset.mem_range.mp hj,(Finset.mem_product.mp hh).1⟩
  rintro ⟨hu,hj,hy⟩
  exact Finset.mem_biUnion.mpr ⟨x.1,hu,Finset.mem_biUnion.mpr ⟨x.2.1,Finset.mem_range.mpr hj,
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_product.mpr
    ⟨Finset.mem_singleton_self _,Finset.mem_product.mpr ⟨hy,Finset.mem_univ _⟩⟩⟩⟩⟩

theorem subset {m' : ℕ} (p₀ : Fuel) (hm : m ≤ m') : V.keys p₀ m ⊆ V.keys p₀ m' := by
  intro x hx
  obtain ⟨hu,hj,hy⟩ := V.mem_keys.mp hx
  exact V.mem_keys.mpr ⟨hu,hj.trans_le hm,hy⟩

theorem cutoff_big (hq : 0 < G.depth q) : 2*G.level q < cutoff G q := by
  exact lt_of_lt_of_le (by linarith [Front.level_gt hq] : 2*G.level q < 4*G.level q) (Nat.le_ceil _)

theorem cutoff_near (hq : 0 < G.depth q) :
    ∀ᶠ y in 𝓝 q, 0 < G.depth y ∧ 2*G.level y ≤ cutoff G q := by
  have hc : ContinuousAt G.level q :=
    continuousAt_const.add (G.cont.continuousAt.inv₀ hq.ne')
  have hl : ContinuousAt (fun y ↦ 2*G.level y) q := continuousAt_const.mul hc
  exact (continuousAt_const.eventually_lt G.cont.continuousAt hq).and
    ((hl.eventually_lt continuousAt_const (cutoff_big hq)).mono fun _ h ↦ h.le)

end Kit

end Rays

end RobustWave
