module

public import Solution.WallNeighborhood

/-! One fixed attenuation power for the second mesh family preserves the first selection throughout the wall collar. -/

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


namespace Anchor

def Near (G : Front B b E o stat) (r : X → ℝ) (m : ℕ) (p₀ : Fuel) (q : ℝ × X) :=
  r q.2 ≤ (p₀.width m (G.height q))⁻¹

theorem collar.protect (hc : Q₀.collar r B.D m) (V : Kit G r A n)
    (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Valid r A) :
    ∃ k : ℕ, ∀ p₀ : Fuel, p₀.Good k → ∀ q, G.Active q → Near G r m p₀ q →
      ∀ y ∈ Select.cube (Key G r A), 1 ≤ p₀.width k (G.height q) * V.gain Q₀ p₀ k y q := by
  obtain ⟨b,hb⟩ := V.deck.threshold
  suffices ∃ k, ∀ z : Fuel × ℝ × X, z.1.Good k → 1 ≤ G.height z.2 →
      G.Active z.2 → Near G r m z.1 z.2 → ∀ y ∈ Select.cube (Key G r A),
        1 ≤ z.1.width k (G.height z.2) * V.gain Q₀ z.1 k y z.2 by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,fun _ hi q ↦ hk (_,q) hi (G.height_one _)⟩
  apply power_test Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R z hh ht hg _ he
  let F := Prod.fst ∘ z
  let Z := Prod.snd ∘ z
  have ha (j : ℕ) : ∀ᶠ i in R.l, (F i).Good j :=
    (ht.eventually (eventually_ge_atTop j)).mono fun i hi ↦ (F i).good_down (hg i) hi
  rcases hh.thin.split (fun i ↦ G.Active (Z i) ∧ Near G r m (F i) (Z i)) with h|h
  · obtain ⟨W,T,hz,hT⟩ := Q₀.track (Z:=Z) hB hf hh (ha _)
      (h.mono fun _ hi ↦ ⟨hi.1,Front.current hi.1.2⟩)
    have hu : UnitAt W 0 (T.get (Q₀.score ∘ F)) := by
      unfold Track.get; rw [hz]
      apply UnitAt.lower W (hh.journey.poly.pow m)
      filter_upwards [ha m,h] with i hi hk
      exact hc _ hi (Z i) hk.1.1 hk.1.2 (by rw [abs_of_nonneg (hf.nonnegative hk.1.1.2)]; exact hk.2)
    have hr := (ha b).mono fun _ hi ↦ hb _ hi
    have hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i) := by
      rw [hz]
      exact h.mono fun _ hi ↦ Apron.inner _ _ _ hi.1.2 (hf.nonnegative hi.1.1.2)
    have hw : ∀ᶠ i in R.l, ∀ y ∈ Select.cube (Key G r A),
        1 ≤ R.ρ i ^ i * V.gain Q₀ (F i) i y (Z i) := by
      apply when_all hh.thin
      intro u h₀
      have hs := Kit.preserve hB hf hv hT hr hp h₀ hu (.inl ht)
      unfold Track.get at hs
      rw [hz] at hs
      exact Kit.Survey.paid hs (Eventually.of_forall fun _ ↦ V.gain_nonneg ..) ht
    filter_upwards [hw] with i hi _ _ u hu
    have ht' := hi u hu
    rw [he] at ht'; exact ht'
  exact h.mono fun _ hi ha hn ↦ (hi ⟨ha,hn⟩).elim

end Anchor

end Rays

end RobustWave
