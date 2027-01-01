module

public import Solution.ScopeInput

/-! A single parameter threshold guarantees that the smooth algebraic repair is well defined, including at the wall and on the exterior region. -/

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

namespace Scope
variable (S : Scope Q₀ r A)

def Arranged (p₀ : Fuel) := p₀.Good S.threshold ∧ S.ready p₀

theorem arrange : ∃ n, ∀ p : Fuel, p.Good n → S.Arranged p := by
  suffices ∃ n, ∀ z : Fuel × ℝ × X, z.1.Good n → 1 ≤ G.height z.2 →
      S.zone z.1 z.2 → Dirichlet.Ready B (fixed r) (Q₀.field z.1)
        (Q₀.H z.1) (A.atMass z.1.N) z.2 by
    obtain ⟨n,hn⟩ := this
    exact ⟨max S.threshold n,fun p hp ↦ ⟨p.good_down hp (le_max_left ..),fun q hq ↦
      hn (p,q) (p.good_down hp (le_max_right ..)) (G.height_one _) hq⟩⟩
  apply power_test Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R y hh ht hg _ _
  let F := Prod.fst ∘ y
  let Z := Prod.snd ∘ y
  have ha : ∀ᶠ i in R.l, (F i).Good S.threshold :=
    (ht.eventually (eventually_ge_atTop S.threshold)).mono fun i hi ↦
      (F i).good_down (hg i) hi
  rcases hh.thin.split (fun i ↦ S.zone (F i) (Z i)) with hz|hz
  · obtain ⟨q,_,hq⟩ := hh.thin.compact (isCompact_Icc.prod S.compact) (hz.mono fun _ hi ↦ hi.1)
    obtain ⟨W,T,he,_,hT⟩ := S.track hh ha hz hq
    have hr := (S.input hT ha (by rw [he]; exact hz)).ready
    rw [he] at hr
    exact hr.mono fun _ h _ ↦ h
  exact hz.mono fun _ h he ↦ (h he).elim

def rawWave (_ : Scope Q₀ r A) (p₀ : Fuel) :=
  Dirichlet.solve B (fixed r) (Q₀.field p₀) (Q₀.H p₀) (A.atMass p₀.N)
def rawShift (_ : Scope Q₀ r A) (p₀ : Fuel) :=
  Dirichlet.shift B (fixed r) (Q₀.field p₀) (Q₀.H p₀) (A.atMass p₀.N)

variable {S}

theorem Arranged.solve (h : S.Arranged p₀) (hz : S.zone p₀ q) :
    Local (d:=d) (S.rawWave p₀) q ∧
    Local (d:=d) (S.rawShift p₀) q ∧
    Lorentz.box B (S.rawWave p₀) q =
      (A.atMass p₀.N + S.rawShift p₀) q *
        S.rawWave p₀ q :=
  (h.2 q hz).equation S.body

end Scope

end Rays

end RobustWave
