module

public import Solution.FilteredSelection

/-! The finite-width correction region and the four-generator hypotheses on every allowed band. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

variable {g₀ : Fuel → Prop}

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

structure Corridor (g₀ : Fuel → Prop) (Q₀ : Anchor G) (r : X → ℝ) (A : MassLaw d X) where
  K : Set X
  compact : IsCompact K
  thick : B.D ⊆ interior K
  k : ℕ
  collar : Q₀.collarOn g₀ r K k
  valid : Q₀.Steady g₀ r A
  full : Q₀.FullCheck g₀ r
  factor : Factor B r
  body : Admissible B

theorem Anchor.corridor (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Steady g₀ r A) (hw : Q₀.FullCheck g₀ r) : Nonempty (Corridor g₀ Q₀ r A) := by
  obtain ⟨D⟩ := G.deck hB hf A
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨K,hK,hk,_⟩ := exists_compact_between hB.2.1 isOpen_univ (subset_univ _)
  obtain ⟨k,h⟩ := Anchor.WallCheck.extend (FullCheck.wall hw) hB hf hv D hK
  exact ⟨⟨K,hK,hk,k,h,hv,hw,hf,hB⟩⟩

namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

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

theorem outside (h : S.zone p₀ q) (hg : p₀.Meets g₀ S.threshold) (hn : r q.2 < 0) :
    Q₀.Paid S.k p₀ q := by
  apply S.collar _ (p₀.relax hg (le_max_left ..)) _ h.1 h.2.1
  have hl : G.height q ≤ 2*G.level q := by
    have he : G.height q ≤ G.level q := (Front.current h.2.1).2.2.1
    linarith [G.height_one q]
  rw [abs_of_neg hn,neg_le]
  exact (h.2.2.shrink h.2.1 (show S.k ≤ S.order from
    (le_max_right ..).trans (le_max_left ..))).valid (G.height_one _) hl

theorem includes (h : G.Active q) (p₀ : Fuel) : S.zone p₀ q :=
  ⟨⟨h.1.1,interior_subset (S.thick h.1.2)⟩,h.2,Apron.inner _ _ _ h.2 (S.factor.nonnegative h.1.2)⟩

end Corridor

namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem input_lower (ht : Q₀.Checked g₀ r T F) (hg : ∀ᶠ i in R.l, (F i).Meets g₀ S.threshold)
    (hz : ∀ᶠ i in R.l, S.zone (F i) (T.atPt i)) :
    UnitAt W 0 (T.get (Q₀.score ∘ F)) := by
  rcases ht.thin.split (fun i ↦ (T.atPt i).2 ∈ B.D) with h|h
  · exact S.full ht ((h.and hz).mono fun _ hi ↦ ⟨⟨⟨hi.2.1.1,hi.1⟩,hi.2.2.1⟩,trivial⟩)
  apply UnitAt.lower W (ht.toRoute.price S.k)
  filter_upwards [h,hz,hg] with i hi he hg
  exact S.outside he hg (S.factor.outer _ hi)

omit [T2Space X] in
theorem input (ht : Q₀.Checked g₀ r T F) (hg : ∀ᶠ i in R.l, (F i).Meets g₀ S.threshold)
    (hz : ∀ᶠ i in R.l, S.zone (F i) (T.atPt i)) :
    Dirichlet.Input B (fixed r) T (Q₀.field ∘ F) (Q₀.H ∘ F) (fun i ↦ A.atMass (F i).N) := by
  have ha := S.valid.field ht
  exact ⟨S.body,Local.of_reg S.factor.fixed_reg,(S.factor.positive_denom S.body _).ne',
    ha.field,S.valid.weight ht,ht.weighs,A.rates T ht.mass,ha.defect,S.input_lower ht hg hz⟩

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem track (hh : Passage R F (G.height ∘ Z))
    (hg : ∀ᶠ i in R.l, (F i).Meets g₀ S.threshold)
    (hz : ∀ᶠ i in R.l, S.zone (F i) (Z i)) (ht : Tendsto Z R.l (𝓝 q)) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ T.limit = q ∧ Q₀.Checked g₀ r T F := by
  have := hh.thin.live
  have hq : q.1 ∈ J G.top := isClosed_Icc.mem_of_tendsto
    (continuous_fst.continuousAt.tendsto.comp ht) (hz.mono fun _ hi ↦ hi.1.1)
  have ha := (tendsto_inv_atTop_zero.comp R.large).neg
  rw [neg_zero] at ha
  have hr : 0 ≤ r q.2 := le_of_tendsto_of_tendsto ha (S.factor.fixed_reg.continuous.continuousAt.tendsto.comp
      ht) ((hz.and hh.scale).mono fun i hi ↦ by
        simp only [Function.comp_apply,hi.2]
        exact S.aperture hi.1)
  have hd := hz.mono fun _ hi ↦ hi.2.1
  let W : Weight R := ⟨fun i ↦ Q₀.H (F i) (Z i),hd.mono fun i hi ↦ Q₀.pos (F i) hi⟩
  let T : Track d X W := ⟨Z,q,ht⟩
  have hp : Journey R F (G.level ∘ Z) := by
    apply hh.nearby
    filter_upwards [hd] with i hi
    have hl : G.height (Z i) ≤ G.level (Z i) := (Front.current hi).2.2.1
    have hu : G.level (Z i) ≤ G.height (Z i)+1 := (Front.current hi).2.2.2
    simp only [Function.comp_apply]
    exact ⟨(Front.level_gt hi).le,by linarith [G.height_one (Z i)],by linarith [G.height_one (Z i)]⟩
  refine ⟨W,T,rfl,rfl,⟨hp,hd⟩,⟨hq,?_⟩,hg.mono (fun i hi ↦
    (F i).relax hi (le_max_right ..)),hz.mono (fun _ hi ↦ hi.2.2.shrink hi.2.1
    (le_max_right ..)),EventuallyEq.rfl⟩
  by_contra hn
  exact (S.factor.outer _ hn).not_ge hr

end Corridor

namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

def Arranged (p₀ : Fuel) := p₀.Meets g₀ S.threshold ∧ S.ready p₀

theorem arrange : ∃ n, ∀ p : Fuel, p.Meets g₀ n → S.Arranged p := by
  suffices ∃ n, ∀ z : Fuel × ℝ × X, z.1.Meets g₀ n → 1 ≤ G.height z.2 →
      S.zone z.1 z.2 → Dirichlet.Ready B (fixed r) (Q₀.field z.1)
        (Q₀.H z.1) (A.atMass z.1.N) z.2 by
    obtain ⟨n,hn⟩ := this
    exact ⟨max S.threshold n,fun p hp ↦ ⟨p.relax hp (le_max_left ..),fun q hq ↦
      hn (p,q) (p.relax hp (le_max_right ..)) (G.height_one _) hq⟩⟩
  apply restricted_test g₀ Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R y hh ht hg _ _
  let F := Prod.fst ∘ y
  let Z := Prod.snd ∘ y
  have ha : ∀ᶠ i in R.l, (F i).Meets g₀ S.threshold :=
    (ht.eventually (eventually_ge_atTop S.threshold)).mono fun i hi ↦
      (F i).relax (hg i) hi
  rcases hh.thin.split (fun i ↦ S.zone (F i) (Z i)) with hz|hz
  · obtain ⟨q,_,hq⟩ := hh.thin.compact (isCompact_Icc.prod S.compact) (hz.mono fun _ hi ↦ hi.1)
    obtain ⟨W,T,he,_,hT⟩ := S.track hh ha hz hq
    have hr := (S.input hT ha (by rw [he]; exact hz)).ready
    rw [he] at hr
    exact hr.mono fun _ h _ ↦ h
  exact hz.mono fun _ h he ↦ (h he).elim

def rawWave (_ : Corridor g₀ Q₀ r A) (p₀ : Fuel) :=
  Dirichlet.solve B (fixed r) (Q₀.field p₀) (Q₀.H p₀) (A.atMass p₀.N)
def rawShift (_ : Corridor g₀ Q₀ r A) (p₀ : Fuel) :=
  Dirichlet.shift B (fixed r) (Q₀.field p₀) (Q₀.H p₀) (A.atMass p₀.N)

variable {S}

theorem Arranged.solve (h : S.Arranged p₀) (hz : S.zone p₀ q) :
    Local (d:=d) (S.rawWave p₀) q ∧
    Local (d:=d) (S.rawShift p₀) q ∧
    Lorentz.box B (S.rawWave p₀) q =
      (A.atMass p₀.N + S.rawShift p₀) q *
        S.rawWave p₀ q :=
  (h.2 q hz).equation S.body

end Corridor

end Rays

end RobustWave
