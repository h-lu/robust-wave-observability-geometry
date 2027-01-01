module

public import Solution.FaceMoment
public import Solution.CoreRates
public import Solution.WaveFront

/-! All orders of the smooth individual weights in any chart are bounded after normalization by the total weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Coat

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

omit [MeasurableSpace X]

theorem moment_grade (hl : ∀ᶠ i in R.l, 1 ≤ L i)
    (hd : ∀ᶠ i in R.l, 0 < D i ∧ N i ≤ D i) (hp : Poly R (rank ∘ D))
    (hv : Grade W 1 c (fun i ↦ value (L i) (D i))) (j : ℕ) :
    Grade W 1 c (fun i ↦ moment (L i) j (N i)) := by
  have hh := (Poly.const R (j.factorial:ℝ) |>.mul (hp.pow j)).mul (Poly.const R (exp 1))
  apply Packet.grade_factor hv hh
  filter_upwards [hl,hd] with i hi hi'
  rw [abs_of_nonneg (moment_nonneg ..)]
  exact compare hi hi'.1 hi'.2 j

variable [IsManifold (Iₑ d) ∞ X]

theorem dir_moment (hl : 0 < l) (hg : Local (d := d) g q)
    (hq : q.2 ∈ (chartAt (Vec d) p).source) (j : ℕ) (v : Site d) :
    dir p v (moment l j ∘ g) q = (2*l*(moment l (j+2) (g q) + moment l (j+3) (g q)) -
      j*moment l (j+1) (g q)) * dir p v g q := by
  have hh := (recurrence hl j (localField p g (coord (d := d) p q))).comp_hasFDerivAt
    (coord p q) ((hg.chart hq).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (moment l j ∘ localField p g) (coord p q) v = _
  rw [hh.fderiv]
  simp only [smul_apply,smul_eq_mul,dir,localField,coord,
    (chartAt (Vec d) p).left_inv hq]

theorem moment_jets (hl : ∀ᶠ i in R.l, 1 ≤ L i) (hp : Poly R L)
    (hg : Local (d := d) g T.limit)
    (hm : ∀ j, Grade W 1 c (T.get fun i ↦ moment (L i) j ∘ g)) (j : ℕ) :
    Jets T 1 c (fun i ↦ moment (L i) j ∘ g) := by
  have ht := Jets.fixed T hg
  have hs (k : ℕ) : T.smooth (fun i ↦ moment (L i) k ∘ g) := by
    filter_upwards [hl,ht.reg] with i hi hi'
    exact hi'.post (moment_reg (by linarith : 0 < L i) k)
  intro m
  induction m generalizing j with
  | zero => exact ⟨hs j,hm j⟩
  | succ m ih =>
    refine Bound.grow (hs j) (hm j) fun v ↦ ?_
    have ha := ((Jets.parameter T (Grade.plain hp W) m).smul 2).mul
      ((ih (j+2)).add (ih (j+3)))
    rw [zero_add,Bool.false_or] at ha
    have hb := (ha.sub ((ih (j+1)).smul (j:ℝ))).mul (ht.next v m)
    rw [add_zero,Bool.or_false] at hb
    apply hb.congr
    filter_upwards [hl,ht.reg,T.source] with i hi hi' hq
    filter_upwards [hi'.eventually_nhds,patch hq] with z hz hz'
    exact (dir_moment (by linarith : 0 < L i) hz hz' j v).symm

end Rays.Coat

end RobustWave
