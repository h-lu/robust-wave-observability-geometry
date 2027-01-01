module

public import Solution.ShiftDecay

/-! Uniform bounds through any prescribed order on the closed cylinder. -/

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

variable {g₀ : Fuel → Prop}
namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

theorem uniform_order (hf : Q₀.Fades) (ht : a < G.top) (n : ℕ) :
    ∃ m, ∀ p : Fuel, p.Meets g₀ m → ∀ z ∈ cylinder B (J a),
      jetSize B (S.shift p) n z.1 z.2 ≤ p.μ⁻¹ := by
  suffices ∃ m, ∀ z : Fuel × ℝ × X, z.1.Meets g₀ m → 1 ≤ G.height z.2 →
      z.2 ∈ cylinder B (J a) → jetSize B (S.shift z.1) n z.2.1 z.2.2 ≤ z.1.μ⁻¹ by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun p hp z ↦ hm (p,z) hp (G.height_one _)⟩
  obtain ⟨l,hl⟩ := S.arrange
  apply restricted_test g₀ Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R y hh ht' hg _ _
  let F := Prod.fst ∘ y
  let Z := Prod.snd ∘ y
  have ha : ∀ᶠ i in R.l, S.Arranged (F i) :=
    (ht'.eventually (eventually_ge_atTop l)).mono fun i hi ↦ hl (F i) ((F i).relax (hg i) hi)
  rcases hh.thin.split (fun i ↦ Z i ∈ cylinder B (J a)) with hz|hz
  · obtain ⟨q,_,hq⟩ := hh.thin.compact (isCompact_Icc.prod S.body.2.1) hz
    have hu : ∀ᶠ i in R.l, jetSize B (S.shift (F i)) n (Z i).1 (Z i).2 ≤ (R.ρ i)⁻¹ := by
      rcases hh.thin.split (fun i ↦ 0 < G.depth (Z i)) with hd|hd
      · exact S.active ht hh ha hz hd hq n
      let W : Weight R := ⟨fun _ ↦ 1,Eventually.of_forall fun _ ↦ one_pos⟩
      let T : Track d X W := ⟨Z,q,hq⟩
      exact Covariant.tensor_bound S.body
        (S.inactive (T:=T) hf ht ha hz (hd.mono fun _ h ↦ le_of_not_gt h)) n
    filter_upwards [hu,hh.scale] with i hi he
    intro _
    apply hi.trans
    rw [he]
    exact inv_anti₀ (F i).pos ((F i).large_mul (G.height_one (Z i)))
  exact hz.mono fun _ h he ↦ (h he).elim

theorem uniform (hf : Q₀.Fades) (ht : a < G.top) (k : ℕ) :
    ∃ m, ∀ p : Fuel, p.Meets g₀ m → CkBound B a (S.shift p) k p.μ⁻¹ := by
  induction k with
  | zero =>
    obtain ⟨m,hm⟩ := S.uniform_order hf ht 0
    refine ⟨m,fun p hp n hn t h x hx ↦ ?_⟩
    exact (Nat.eq_zero_of_le_zero hn).symm ▸ hm p hp (t,x) ⟨h,hx⟩
  | succ k ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨m,hm⟩ := S.uniform_order hf ht (k+1)
    refine ⟨max l m,fun p hp n hn t h x hx ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl|he
    · exact hm p (p.relax hp (le_max_right ..)) (t,x) ⟨h,hx⟩
    exact hl p (p.relax hp (le_max_left ..)) n (Nat.le_of_lt_succ he) t h x hx

end Corridor

end Rays

end RobustWave
