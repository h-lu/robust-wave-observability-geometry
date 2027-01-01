module

public import Solution.WallFork

/-! A glancing test has a pair of arbitrarily close copies with transverse minimizing directions. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Boundary.fork (hw : WeakWall B) (hb : Boundary B p ρ z.2)
    (hf : Sm f) (hg : GoodDir B p z.2 (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) v)
    (ho : 0 < fderiv ℝ f z (0,unitOut B p ρ z.2))
    (ht : up → fderiv ℝ f z (1,0) < 0) (hv : fderiv ℝ ρ z.2 v = 0) :
    ∃ g, Fork B p up z f g := by
  obtain ⟨V,hV,hv',hd⟩ := hb.tilt hB hw hf hg ho hv
  let g := sweepWall V f
  have hs : ∀ᶠ y : Site d in 𝓝 z, SmAt g y :=
    (continuousAt_snd.eventually hv').mono fun _ hy ↦ sweepWall_reg hf hy.1
  have hc : ContinuousAt (fun a : ℝ × Site d ↦ V a.2.2) (0,z) :=
    hv'.self_of_nhds.1.continuousAt.tendsto.comp continuousAt_snd.snd.tendsto
  let L := fun a : ℝ × Site d ↦ fderiv ℝ (vary a.1 f g) a.2
  let H := fun a : ℝ × Site d ↦ fderiv ℝ (fderiv ℝ (vary a.1 f g)) a.2
  let A := fun a : ℝ × Site d ↦ a.2.2
  have hA : ContinuousAt A (0,z) := continuousAt_snd.snd
  have hL : ContinuousAt L (0,z) ∧ ContinuousAt H (0,z) :=
    vary_jets (u:=Prod.snd) (a:=((0:ℝ),z)) hf.contDiffAt hs.self_of_nhds
      continuousAt_snd continuousAt_fst
  have hz : vary 0 f g = f := by ext; simp [vary]
  have hg' : GoodDir B p z.2 (L (0,z)) (H (0,z)) v := by simpa [L,H,hz] using hg
  have ho' : 0 < L (0,z) (0,unitOut B p ρ z.2) := by simpa [L,hz] using ho
  have ht' : up → L (0,z) (1,0) < 0 := by simpa [L,hz] using ht
  obtain ⟨W,hW,hW',hgood⟩ := hg'.persist (A₀:=A) (a₀:=(0,z)) hB hb.1 hA hL.1 hL.2
  have hpos : 0 < gForm B p (A (0,z)) (W (0,z)) (V z.2) := by
    rw [hV,hW]
    exact zero_lt_one.trans_eq hg.1.1.1.symm
  have hneg : ContinuousAt (fun a : ℝ × Site d ↦ fderiv ℝ g a.2 (nullV (V a.2.2))) (0,z) :=
    (((hs.self_of_nhds.fderiv_right (m:=∞) (by simp)).continuousAt).comp
      (continuousAt_snd (p:=((0:ℝ),z)))).clm_apply (continuousAt_const.prodMk_nhds hc)
  rw [←hV] at hd
  refine ⟨g,?_⟩
  filter_upwards [continuousAt_snd.eventually hs,hgood,hb.sign_near (A₀:=A) (a₀:=(0,z)) hB ho' hA hL.1,
    time_near ht' hL.1,hA.eventually (hb.near_wall hB),hA.eventually hv',
    hA.eventually ((chartAt _ p).open_target.eventually_mem hb.1),
    (hB.form_cont hA hb.1 hW' hc).eventually (lt_mem_nhds hpos),
    hneg.eventually (gt_mem_nhds hd)] with a hr hg'' hn ht'' hw' hu hx hp hd'
  refine ⟨hr,fun he hm ↦ ⟨vary_regular hf.contDiffAt hr _,hx,ht'',?_⟩⟩
  by_cases hy : (chartAt (Vec d) p).symm (A a) ∈ frontier B.D
  · obtain ⟨w,hg₀,hw₀⟩ := hg''.turn hB (hw' hy) hn hu.2.2 hp hu.2.1
      (fork_sign hf hr hd' he hm)
    exact ⟨w,hg₀,fun _ ↦ ⟨ρ,hw' hy,hn,hw₀⟩⟩
  exact ⟨W a,hg'',fun h ↦ (hy h).elim⟩

theorem Slants.fork (hw : WeakWall B) (h : Slants B p up f z) (hf : Sm f)
    (hx : z.2 ∈ (chartAt (Vec d) p).target) : ∃ g, Fork B p up z f g := by
  obtain ⟨ho,ht,v,hg⟩ := h.2
  by_cases hp : (chartAt (Vec d) p).symm z.2 ∈ frontier B.D
  · obtain ⟨ρ,hρ,hn⟩ := ho hp
    by_cases hv : fderiv ℝ ρ z.2 v = 0
    · exact hρ.fork hB hw hf hg hn ht hv
    exact ⟨0,regular_fork hB hf hx ⟨ht,v,hg,fun _ ↦ ⟨ρ,hρ,hn,hv⟩⟩⟩
  exact ⟨0,regular_fork hB hf hx ⟨ht,v,hg,fun h ↦ (hp h).elim⟩⟩

end Rays

end RobustWave
