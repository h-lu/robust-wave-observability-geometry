module

public import Solution.DoubleSelection

/-! Uniform hypotheses for the exact correction on a compact slab, extending slightly into the ambient exterior. -/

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


structure Scope (Q₀ : Anchor G) (r : X → ℝ) (A : MassLaw d X) where
  K : Set X
  compact : IsCompact K
  thick : B.D ⊆ interior K
  k : ℕ
  collar : Q₀.collar r K k
  valid : Q₀.Valid r A
  full : Q₀.Full r
  factor : Factor B r
  body : Admissible B

theorem Anchor.scope (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Valid r A) (hw : Q₀.Full r) : Nonempty (Scope Q₀ r A) := by
  obtain ⟨D⟩ := G.deck hB hf A
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨K,hK,hk,_⟩ := exists_compact_between hB.2.1 isOpen_univ (subset_univ _)
  obtain ⟨k,h⟩ := Anchor.Wall.extend (Full.wall hw) hB hf hv D hK
  exact ⟨⟨K,hK,hk,k,h,hv,hw,hf,hB⟩⟩

namespace Scope
variable (S : Scope Q₀ r A)

def order := max (max 1 S.k) Q₀.width
def threshold := max S.k Q₀.threshold

def zone (p₀ : Fuel) (q : ℝ × X) :=
  q ∈ J G.top ×ˢ S.K ∧ 0 < G.depth q ∧ Apron G r p₀ S.order q

def ready (p₀ : Fuel) := ∀ q, S.zone p₀ q →
  Dirichlet.Ready B (fixed r) (Q₀.field p₀) (Q₀.H p₀) (A.atMass p₀.N) q

omit [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem aperture (h : S.zone p₀ q) :
    -(p₀.scale (G.height q))⁻¹ ≤ r q.2 := by
  have hm : 1 ≤ S.order := (le_max_left ..).trans (le_max_left ..)
  have hh := G.height_one q
  have hl : G.height q ≤ 2*G.level q := by
    have he : G.height q ≤ G.level q := (Front.current h.2.1).2.2.1
    linarith
  exact (neg_le_neg (inv_anti₀ (p₀.scale_pos hh) (p₀.scale_le_width hh hm))).trans
    (h.2.2.valid hh hl)

theorem outside (h : S.zone p₀ q) (hg : p₀.Good S.threshold) (hn : r q.2 < 0) :
    Q₀.Paid S.k p₀ q := by
  apply S.collar _ (p₀.good_down hg (le_max_left ..)) _ h.1 h.2.1
  have hl : G.height q ≤ 2*G.level q := by
    have he : G.height q ≤ G.level q := (Front.current h.2.1).2.2.1
    linarith [G.height_one q]
  rw [abs_of_neg hn,neg_le]
  exact (h.2.2.shrink h.2.1 (show S.k ≤ S.order from
    (le_max_right ..).trans (le_max_left ..))).valid (G.height_one _) hl

theorem includes (h : G.Active q) (p₀ : Fuel) : S.zone p₀ q :=
  ⟨⟨h.1.1,interior_subset (S.thick h.1.2)⟩,h.2,Apron.inner _ _ _ h.2 (S.factor.nonnegative h.1.2)⟩

end Scope

end Rays

end RobustWave
