module

public import Solution.FaceDistance
public import Solution.FlatCovariant

/-! Every directional derivative of both corrected fields tends to zero faster than distance to the edge. -/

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

theorem word_rapid (ha : S.Arranged p₀) (hf : Q₀.Fades)
    (hp : z.2 ∈ (chartAt (Vec d) p).target) (he : G.depth (decode p z) ≤ 0)
    (ht : Tendsto Y R.l (𝓝 z))
    (hh : Passage R (fun _ ↦ p₀) (G.height ∘ decode p ∘ Y))
    (hz : ∀ᶠ i in R.l, S.zone p₀ (decode p (Y i)))
    (hv : f = S.rawWave p₀ ∨ f = S.rawShift p₀) (w : List (Site d)) :
    Rapid R (fun i ↦ word w (localField p (S.cut p₀ f)) (Y i)) := by
  have hg : ∀ᶠ _ in R.l, p₀.Good S.threshold := Eventually.of_forall fun _ ↦ ha.1
  obtain ⟨W,T,hT,hq,hu⟩ := S.track hh hg hz ((decode_regular hp).continuousAt.tendsto.comp ht)
  have hd : G.depth T.limit ≤ 0 := hq.symm ▸ he
  have hs := S.switch_jets hf hu hd
  have hi := S.input hu hg (by rw [hT]; exact hz)
  have hx : T.limit.2 ∈ (chartAt (Vec d) p).source := by
    rw [hq]; exact (chartAt (Vec d) p).map_target hp
  have hy : (T.chart hx).atPt =ᶠ[R.l] Y := by
    filter_upwards [ht.eventually (target_near hp)] with i hi
    change coord p (T.atPt i) = Y i
    rw [hT]
    exact coord_decode hi
  have hj : Jets T 1 false (fun _ ↦ S.cut p₀ f) ∨ Jets T 0 true (fun _ ↦ S.cut p₀ f) := by
    rcases hv with rfl|rfl
    · exact Or.inl (hs.mul hi.wave)
    · exact Or.inr (hs.mul hi.potential)
  rcases hj with hj|hj
  · refine (weight_decay (hf.rapid hu hd) (words_jets (hj.chart hx) w).value).congr ?_
    exact hy.mono fun _ h ↦ congrArg _ h
  · refine (words_jets (hj.chart hx) w).value.rap.congr ?_
    exact hy.mono fun _ h ↦ congrArg _ h

theorem word_limit (ha : S.Arranged p₀) (hf : Q₀.Fades)
    (hp : z.2 ∈ (chartAt (Vec d) p).target) (hq : decode p z ∈ S.strip)
    (he : G.depth (decode p z) ≤ 0)
    (v : Ultrafilter (Site d)) (hv : ↑v ≤ 𝓝 z)
    (hd : ∀ᶠ y : Site d in (v : Filter (Site d)), 0 < G.depth (decode p y))
    (hu : f = S.rawWave p₀ ∨ f = S.rawShift p₀) (w : List (Site d)) :
    Tendsto (fun y ↦ ‖y-z‖⁻¹ * ‖word w (localField p (S.cut p₀ f)) y‖) v (𝓝 0) := by
  have ht := (decode_regular hp).continuousAt.tendsto.mono_left hv
  rcases v.em (fun y ↦ S.argument p₀ (decode p y) < -1) with ho|ho
  · apply tendsto_const_nhds.congr'
    filter_upwards [ho,hd,hv (target_near hp)] with y hy hy' hpy
    have hc : localField p (S.cut p₀ f) =ᶠ[𝓝 y] 0 :=
      (S.cut_off hy' hy f).comp_tendsto (decode_regular hpy).continuousAt
    rw [(word_congr hc w).eq_of_nhds,word_of_zero,Pi.zero_apply,norm_zero,mul_zero]
  have hz : ∀ᶠ y : Site d in (v : Filter (Site d)), S.zone p₀ (decode p y) := by
    filter_upwards [ho,hd,ht.eventually (S.open_strip.eventually_mem hq)] with y hy hy' hpy
    exact S.reaches hpy hy' (le_of_not_gt hy)
  have hl := Front.height_limit ht hd he
  let R : Scale (Site d) := ⟨v,fun y ↦ p₀.scale (G.height (decode p y)),hl.const_mul_atTop p₀.pos⟩
  have hh : Passage R (fun _ ↦ p₀) (G.height ∘ decode p ∘ id) :=
    fixed_passage ⟨v,rfl⟩ p₀ (Eventually.of_forall fun _ ↦ G.height_one _)
      (Eventually.of_forall fun _ ↦ rfl) hl
  have hi : Tendsto id R.l (𝓝 z) := tendsto_id.mono_left hv
  have hr := S.word_rapid ha hf hp he hi hh hz hu w
  have hc := Front.inverse_distance hp he hi hh hd
  exact (hc.mul_rapid (hr.mono (g:=fun y ↦ ‖word w (localField p (S.cut p₀ f)) y‖)
    (by simp))).limit

end Scope

end Rays

end RobustWave
