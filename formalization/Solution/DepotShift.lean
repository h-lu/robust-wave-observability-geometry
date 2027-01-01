module

public import Solution.RapidDistance

/-! Rapid coordinate shifts keep the band comparable and put the shifted point in every required exterior region. -/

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
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

namespace Depot
variable (U : Depot G r A) {D₀ : Mode d n} {j' : ℕ} {ν K τ : ℝ}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ}
  {Y : ι → Site d} {L₁ : ι → Site n} {U : Depot G r A}


omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem factor_local (h : z ∈ closedBall U.C.o U.P.rad) : U.C.H z.2 = r (U.fromChart z).2 :=
  (U.P.smooth _ h).profile.eval

variable (hh : Passage R F J₁) (he : ∀ᶠ i in R.l, U.Center (J₁ i) (Z i))
  (ha : CloseBy R Y (U.atChart ∘ Z))

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem fits (hd : ∀ᶠ i in R.l, Z i ∈ U.P.inner)
    (ha : CloseBy R Y (U.atChart ∘ Z)) :
    ∀ᶠ i in R.l, Y i ∈ closedBall U.C.o U.P.rad := by
  have ht := (Rapid.limit ha).eventually_lt_const (half_pos U.P.radius)
  filter_upwards [ht,hd] with i hi hi'
  have hk : dist ((U.atChart ∘ Z) i) U.C.o < U.P.rad/4 := hi'.2
  exact mem_closedBall.mpr ((dist_triangle _ ((U.atChart ∘ Z) i) _).trans
    (by linarith [U.P.radius]))

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem shift_wall (ht : Tendsto (U.atChart ∘ Z) R.l (𝓝 z))
    (ho : ∀ᶠ i in R.l, Z i ∈ U.P.outer ∧ 0 ≤ r (Z i).2)
    (hd : ∀ᶠ i in R.l, Y i ∈ closedBall U.C.o U.P.rad)
    (ha : CloseBy R Y (U.atChart ∘ Z)) :
    Rapid R (fun i ↦ min (r (U.fromChart (Y i)).2) 0) := by
  apply Rapid.mono (ha.map ht (g:=fun z ↦ U.C.H z.2)
    (U.C.profile.reg.comp contDiff_snd).contDiffAt)
  filter_upwards [ho,hd] with i hi hi'
  simp only [Function.comp_apply,atChart,Real.dist_eq,abs_abs,
    factor_local hi',U.P.factor_eq hi.1]
  have hh := hi.2
  rcases le_total (r (U.fromChart (Y i)).2) 0 with h|h
  · rw [min_eq_left h,abs_of_nonpos h,abs_of_nonpos (by linarith : r (U.fromChart (Y i)).2 -
        r (Z i).2 ≤ 0)]
    linarith
  rw [min_eq_right h,abs_zero]
  exact abs_nonneg _

include hh he ha
omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem shift_band :
    Journey R F (G.level ∘ U.fromChart ∘ Y) ∧
    ∀ᶠ i in R.l, 0 < G.depth (U.fromChart (Y i)) := by
  have hl := ((hh.journey.band.mul (Poly.const R U.L)).mul_rapid ha).limit
  have hd : ∀ᶠ i in R.l, 0 < G.depth (U.fromChart (Y i)) ∧
      J₁ i ≤ 2*G.level (U.fromChart (Y i)) ∧ G.level (U.fromChart (Y i)) ≤ 4*J₁ i := by
    filter_upwards [he,fits (he.mono fun _ h ↦ h.inner) ha,
      hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hu hv
    apply hi.band.comparable
    have hx := mul_le_mul_of_nonneg_left
      (U.lip _ (U.P.decoded hu) _ hi.outer) hi.band.pos.le
    rw [coord_decode (U.P.target hu)] at hx
    simp only [Pi.mul_apply,Function.comp_apply,atChart] at hv
    exact hx.trans (by rw [←mul_assoc]; exact hv.le)
  exact ⟨hh.nearby (hd.mono fun i hi ↦ ⟨(Front.level_gt hi.1).le,
    by change _ ≤ 4*G.level (U.fromChart (Y i)); linarith [hi.2.1,Front.level_gt hi.1],
    hi.2.2⟩),hd.mono fun _ hi ↦ hi.1⟩


end Depot

end Rays

end RobustWave
