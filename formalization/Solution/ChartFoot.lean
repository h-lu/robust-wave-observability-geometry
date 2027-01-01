module

public import Solution.ChartScore

/-! Projection to the wall at the same physical time and transfer of the generator lower bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]
open Measurement Waves
variable {n j m : ℕ} {M : Mode (d+1) n} {D₀ : P₀.Collection p₀}
  {A : Compass B r} {v₀ : ℕ → ℝ}
local notation "cₐ" => chartAt (Vec (d+1)) A.p
local notation "cₗ" => chartAt (Vec (d+1)) L.guide.p
variable {D : ∀ i, P₀.Collection (p₁ i)} {v₁ : ι → ℕ → ℝ}
  {Y : ι → ℝ × X} {H : ι → Site n} {T : ι → Site (d+1)}
  {α : ι → ℕ}


variable {K : Set X}
def focus (B : Body (d+1) X) (s : ℝ) (K : Set X) := J s ×ˢ (B.D ∩ K)

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem center (h : Course R₁ p₁) (hs : s < P₀.b) (hk : IsClosed K)
    (ha : ∀ᶠ i in R₁.l, Y i ∈ focus B s K) :
    ∃ L ∈ P₀.grid.blocks, ∃ q, q.2 ∈ K ∧ L.K ∈ 𝓝 q.2 ∧ Plot P₀ L R₁ p₁ Y q := by
  obtain ⟨q,hq,ht⟩ := h.thin.compact (isCompact_Icc.prod (P₀.body.2.1.inter_right hk)) ha
  obtain ⟨L,hL,hl⟩ := P₀.grid.covers _ hq.2.1
  refine ⟨L,hL,q,hq.2.2,hl,h,ht,?_,(abs_le.mpr hq.1).trans_lt hs,hq.2.1,mem_of_mem_nhds hl⟩
  exact ((ht.snd_nhds.eventually hl).and (ha.mono fun _ hi ↦ hi.2.1))

def foot (L : ChartBlock B r) (z : Rays.Site (d+1)) :=
  (z.1,L.guide.up (L.guide.down z.2))

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem Plot.feet (h : Plot P₀ L R₁ p₁ Y q₀) (hr : Rapid R₁ (fun i ↦ r (Y i).2)) :
    CloseBy R₁ (foot L ∘ coordinates L ∘ Y) (coordinates L ∘ Y) ∧
    ∀ᶠ i in R₁.l, L.guide.R (foot L (coordinates L (Y i))).2 = 0 := by
  have hh : ∀ᶠ i in R₁.l, L.guide.R (foot L (coordinates L (Y i))).2 = 0 ∧
      dist (foot L (coordinates L (Y i))) (coordinates L (Y i)) ≤ L.guide.M * |r (Y i).2| := by
    filter_upwards [h.mem,hr.limit.abs.eventually_lt_const
      (show |(0:ℝ)| < L.guide.M⁻¹ by rw [abs_zero]; exact inv_pos.mpr L.guide.pos)] with i hi he
    obtain ⟨hv,hd⟩ := (L.valid hi.1).2.atPoint.retract (by rw [factor_eq hi.1]; exact he.le)
    refine ⟨hv,?_⟩
    rw [←factor_eq hi.1]
    apply le_trans _ hd
    rw [foot,Prod.dist_eq,dist_self]
    exact max_le_max dist_nonneg le_rfl |>.trans (max_self _).le
  refine ⟨?_,hh.mono fun _ hi ↦ hi.1⟩
  apply ((Poly.const R₁ L.guide.M).mul_rapid hr).mono
  filter_upwards [hh] with i hi
  rw [abs_of_nonneg dist_nonneg,Pi.mul_apply,abs_mul,abs_of_pos L.guide.pos]
  exact hi.2

theorem wall_unit (h : Course R₁ p₁) (hs : s < P₀.b)
    (hk : IsClosed K) (hi : K ⊆ interior P₀.I)
    (ha : ∀ᶠ i in R₁.l, Y i ∈ focus B s K) (hr : Rapid R₁ (fun i ↦ r (Y i).2))
    (hw : ∀ᶠ i in R₁.l, Won .wall (D i) s 0 m (v₁ i)) :
    ∃ W : Weight R₁, UnitAt W 0 (fun i ↦ score (D i) (v₁ i) (Y i)) := by
  obtain ⟨L,hL,q,hq,hc,hp⟩ := center h hs hk ha
  obtain ⟨hf,he⟩ := hp.feet hr
  let T := foot L ∘ coordinates L ∘ Y
  have ht := hf.tendsto hp.limit
  have hh : Tendsto (decode L.guide.p ∘ T) R₁.l (𝓝 q) := by
    obtain ⟨W,Z,hZ,hq',_,_⟩ := hp.shift hf
    have hh := Z.tend
    rw [hZ,hq'] at hh
    exact hh
  have hmem := (hh.snd_nhds.eventually hc).and
    (hh.snd_nhds.eventually (mem_interior_iff_mem_nhds.mp (hi hq)))
  have hz : ∀ᶠ i in R₁.l, Eligible L .wall P₀ s 0 (p₁ i) (decode L.guide.p (T i)) := by
    filter_upwards [he,hmem,ha,ht.snd_nhds.eventually (L.valid hp.chart).2.atPoint.profile.eq]
      with i hi' hm hy hy'
    have hx : r (decode L.guide.p (T i)).2 = 0 := hy'.symm.trans hi'
    have hd : (decode L.guide.p (T i)).2 ∈ B.D := by
      by_contra hn
      exact (P₀.factor.outer _ hn).ne hx
    exact ⟨hy.1,⟨⟨(neg_le_neg hs.le).trans hy.1.1,hy.1.2.trans hs.le⟩,hm.1,hd,hm.2⟩,
      fun _ ↦ hx,fun hn ↦ (hn rfl).elim⟩
  obtain ⟨W,hu⟩ := score_unit h hs hL hw (Y:=decode L.guide.p ∘ T) hz
  exact ⟨W,hu.stable (hp.compare D (hw.mono fun _ h ↦ h.mem) hf)⟩

end Recovery.Compass.Plan

end RobustWave
