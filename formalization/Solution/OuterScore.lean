module

public import Solution.ChartThreshold

/-! Transferring the central lower bound to exterior points by a time-preserving retraction. -/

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


variable {K : Set X} {K' : Set X}

omit [T2Space X] in
theorem foot_tracks (h : Course R₁ p₁) (hs : s < P₀.b) (hk : K ∈ 𝓝 q₀.2)
    (hl : L.K ∈ 𝓝 q₀.2)
    (ha : ∀ᶠ i in R₁.l, (Y i).1 ∈ J s) (ht : Tendsto Y R₁.l (𝓝 q₀))
    (hr : Rapid R₁ (fun i ↦ r (Y i).2)) :
    let U := foot L ∘ coordinates L ∘ Y
    let F := decode L.guide.p ∘ U
    Plot P₀ L R₁ p₁ F q₀ ∧ CloseBy R₁ (coordinates L ∘ Y) (coordinates L ∘ F) ∧
    (∀ᶠ i in R₁.l, F i ∈ focus B s K) := by
  have := h.thin.live
  let U := foot L ∘ coordinates L ∘ Y
  let F := decode L.guide.p ∘ U
  have hm := ht.snd_nhds.eventually hl
  have hq : q₀.2 ∈ L.K := mem_of_mem_nhds hl
  have hb : r q₀.2 = 0 :=
    tendsto_nhds_unique (P₀.factor.reg.continuous.continuousAt.tendsto.comp ht.snd_nhds) hr.limit
  have hd : q₀.2 ∈ B.D := by by_contra hn; exact (P₀.factor.outer _ hn).ne hb
  have hc : Tendsto (coordinates L ∘ Y) R₁.l (𝓝 (coordinates L q₀)) :=
    (coord_regular (z:=q₀) (L.valid hq).1).continuousAt.tendsto.comp ht
  have hh : ∀ᶠ i in R₁.l, L.guide.R (U i).2 = 0 ∧
      dist (U i) (coordinates L (Y i)) ≤ L.guide.M * |r (Y i).2| := by
    filter_upwards [hm,hr.limit.abs.eventually_lt_const
      (show |(0:ℝ)| < L.guide.M⁻¹ by rw [abs_zero]; exact inv_pos.mpr L.guide.pos)] with i hi he
    obtain ⟨hv,hv'⟩ := (L.valid hi).2.atPoint.retract (by rw [factor_eq hi]; exact he.le)
    refine ⟨hv,?_⟩
    rw [←factor_eq hi]
    apply le_trans _ hv'
    simp only [U,Function.comp_apply,foot,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact le_rfl
  have hclose : CloseBy R₁ U (coordinates L ∘ Y) := by
    apply ((Poly.const R₁ L.guide.M).mul_rapid hr).mono
    filter_upwards [hh] with i hi
    rw [abs_of_nonneg dist_nonneg,Pi.mul_apply,abs_mul,abs_of_pos L.guide.pos]
    exact hi.2
  have hu := hclose.tendsto hc
  have hx := (L.valid hq).2.atPoint.profile
  have hf : Tendsto F R₁.l (𝓝 q₀) := by
    have hh' := (decode_regular (z:=coordinates L q₀) hx.target).continuousAt.tendsto.comp hu
    rwa [show decode L.guide.p (coordinates L q₀) = q₀ from decode_coord (L.valid hq).1] at hh'
  have hi : ∀ᶠ i in R₁.l, (F i).2 ∈ B.D := by
    filter_upwards [hh,hu.snd_nhds.eventually hx.eq] with i hi he
    by_contra hn
    exact (P₀.factor.outer _ hn).ne (he.symm.trans hi.1)
  have hj : q₀.1 ∈ J s := isClosed_Icc.mem_of_tendsto ht.fst_nhds ha
  refine ⟨⟨h,hf,(hf.snd_nhds.eventually hl).and hi,(abs_le.mpr hj).trans_lt hs,hd,hq⟩,?_,?_⟩
  · apply Rapid.congr hclose.symm
    filter_upwards [hu.eventually (target_near (z:=coordinates L q₀) hx.target)] with i he
    exact congrArg (dist (coordinates L (Y i))) (coord_decode he).symm
  exact ha.and (hi.and (hf.snd_nhds.eventually hk))

theorem outer_score (h : Course R₁ p₁) (hs : s < P₀.b) (hk : IsCompact K') (hi : K' ⊆ interior K)
    (ha : ∀ᶠ i in R₁.l, Y i ∈ J s ×ˢ K') (hr : Rapid R₁ (fun i ↦ r (Y i).2))
    (hw : ∀ᶠ i in R₁.l, Chosen (D i) s K m (v₁ i)) :
    ∃ W : Weight R₁, UnitAt W 0 (fun i ↦ score (D i) (v₁ i) (Y i)) := by
  obtain ⟨q,hq,ht⟩ := h.thin.compact (isCompact_Icc.prod hk) ha
  have := h.thin.live
  have he : r q.2 = 0 :=
    tendsto_nhds_unique (P₀.factor.reg.continuous.continuousAt.tendsto.comp ht.snd_nhds) hr.limit
  have hd : q.2 ∈ B.D := by by_contra hn; exact (P₀.factor.outer _ hn).ne he
  obtain ⟨L,_,hl⟩ := P₀.grid.covers _ hd
  obtain ⟨hp,hc,hf⟩ := foot_tracks h hs (mem_interior_iff_mem_nhds.mp (hi hq.2)) hl
    (ha.mono fun _ hi ↦ hi.1) ht hr
  let W : Weight R₁ := ⟨fun _ ↦ 1,Eventually.of_forall fun _ ↦ zero_lt_one⟩
  let F := decode L.guide.p ∘ foot L ∘ coordinates L ∘ Y
  have hu : UnitAt W 0 (fun i ↦ score (D i) (v₁ i) (F i)) :=
    UnitAt.lower W (h.mu.pow m) ((hw.and hf).mono fun i hi ↦ hi.1.paid _ hi.2)
  refine ⟨W,hu.stable ?_⟩
  apply (hp.compare D (hw.mono fun _ hh ↦ hh.cube) hc).neg.congr
  filter_upwards [ht.snd_nhds.eventually hl] with i hh
  simp only [Pi.neg_apply,Pi.sub_apply,neg_sub,Function.comp_apply,coordinates,
    decode_coord (r:=Y i) (L.valid hh).1]
  rfl

end Recovery.Compass.Plan

end RobustWave
