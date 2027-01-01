module

public import Solution.WallDisplacement

/-! A single inverse power controls a two-sided collar of the wall over a compact subset of the ambient manifold. -/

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
def Wall (Q₀ : Anchor G) (r : X → ℝ) := Q₀.Controls r fun _ q ↦ r q.2 = 0
def collar (Q₀ : Anchor G) (r : X → ℝ) (K : Set X) (m : ℕ) :=
  ∀ p₀ : Fuel, p₀.Good m → ∀ q ∈ J G.top ×ˢ K, 0 < G.depth q →
    |r q.2| ≤ (p₀.width m (G.height q))⁻¹ → Q₀.Paid m p₀ q
end Anchor

theorem BoundaryProbe.paid (h : BoundaryProbe Q₀ r R F Z q) (hB : Admissible B)
    (hv : Q₀.Valid r A) (hw : Q₀.Wall r)
    (D : Deck G r A) {α₀ : ι → ℕ} (ha : Tendsto α₀ R.l atTop) :
    ∀ᶠ i in R.l, 1 ≤ R.ρ i ^ α₀ i * Q₀.score (F i) (Z i) := by
  have := h.pass.thin.live
  have hd : 0 ≤ G.depth q :=
    ge_of_tendsto (G.cont.continuousAt.tendsto.comp h.tend) (h.depth.mono fun _ hi ↦ hi.le)
  rcases le_or_gt (G.inside q) G.pad with hi|hi
  · obtain ⟨U,_,hq,_⟩ := D.covers _ h.physical hd hi
    obtain ⟨W,T,he,ht,_,_⟩ := h.nearby_test hq (h.feet hq).1
    have hu := hw ht (by rw [he]; exact h.foot_active hq)
    unfold Track.get at hu
    rw [he] at hu
    exact Kit.Survey.paid (hu.stable (h.score_shift hq hB hv))
      (Eventually.of_forall fun _ ↦ Q₀.score_nonneg ..) ha
  obtain ⟨W,T,he,ht⟩ := h.test
  have hh : ∀ᶠ i in R.l, G.pad < G.inside (T.atPt i) := by
    rw [he]
    exact (G.cin.continuousAt.tendsto.comp h.tend).eventually_const_lt hi
  have hu := hv.core ht (hv.deep ht hh)
  unfold Track.get at hu
  rw [he] at hu
  exact Kit.Survey.paid hu (Eventually.of_forall fun _ ↦ Q₀.score_nonneg ..) ha

theorem Anchor.Wall.extend (hw : Q₀.Wall r) (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Valid r A) (D : Deck G r A) {K : Set X} (hK : IsCompact K) :
    ∃ m, Q₀.collar r K m := by
  suffices ∃ m, ∀ z : Fuel × ℝ × X, z.1.Good m → 1 ≤ G.height z.2 →
      z.2 ∈ J G.top ×ˢ K → 0 < G.depth z.2 → |r z.2.2| ≤ (z.1.width m (G.height z.2))⁻¹ →
        Q₀.Paid m z.1 z.2 by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun p hp q ↦ hm (p,q) hp (G.height_one _)⟩
  apply power_test Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R y hh ht hg _ he
  let F := Prod.fst ∘ y
  let Z := Prod.snd ∘ y
  have ha : ∀ᶠ i in R.l, (F i).Good Q₀.threshold :=
    (ht.eventually (eventually_ge_atTop Q₀.threshold)).mono fun i hi ↦ (F i).good_down (hg i) hi
  rcases hh.thin.split (fun i ↦ Z i ∈ J G.top ×ˢ K ∧ 0 < G.depth (Z i) ∧
      |r (Z i).2| ≤ (R.ρ i ^ i)⁻¹) with h|h
  · have hr : Rapid R (fun i ↦ r (Z i).2) := rapid_rising ht (h.mono fun _ hi ↦ hi.2.2)
    obtain ⟨q,hq,hz⟩ := hh.thin.compact (isCompact_Icc.prod hK) (h.mono fun _ hi ↦ hi.1)
    have := hh.thin.live
    have hq' : r q.2 = 0 := tendsto_nhds_unique (hf.reg.continuous.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hz))
      hr.limit
    have hb : BoundaryProbe Q₀ r R F Z q := ⟨hh,ha,h.mono fun _ hi ↦ hi.1.1,
      h.mono fun _ hi ↦ hi.2.1,hr,hz,hq.1,by by_contra hn; exact (hf.outer _ hn).ne hq'⟩
    filter_upwards [hb.paid hB hv hw D ht] with i hi _ _ _
    rw [he] at hi; exact hi
  filter_upwards [h] with i hi hk hd hr
  apply (hi ⟨hk,hd,?_⟩).elim
  rw [he]; exact hr

end Rays

end RobustWave
