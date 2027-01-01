module

public import Solution.SmoothScale

/-! The smooth transition preserves polynomial bounds on jets, including unbounded inputs. -/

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


def toggle (x : ℝ) := Real.smoothTransition (2*(x+1))

theorem toggle_smooth : ContDiff ℝ ∞ toggle :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ ↦ 2*(x+1)))

theorem toggle_zero (h : a ≤ -1) : toggle a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith : 2*(a+1) ≤ 0)
theorem toggle_one (h : -(1/2) ≤ a) : toggle a = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*(a+1))

variable [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] in
theorem dir_post {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hg : Local (d:=d) g q)
    (hq : q.2 ∈ (chartAt (Vec d) p).source) (v : Site d) :
    dir p v (φ ∘ g) q = deriv φ (g q) * dir p v g q := by
  have hh := ((hφ.differentiable (by simp) (localField p g (coord (d:=d) p q))).hasDerivAt
    ).comp_hasFDerivAt (coord p q) ((hg.chart hq).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (φ ∘ localField p g) (coord p q) v = _
  rw [hh.fderiv]
  simp only [smul_apply,smul_eq_mul,dir,localField,coord,
    (chartAt (Vec d) p).left_inv hq]

omit [MeasurableSpace X] in
theorem post_jets (hh : Jets T 0 false H₀) (ht : Tendsto (T.get H₀) R.l (𝓝 a))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Jets T 0 false (fun i ↦ φ ∘ H₀ i) := by
  have hs {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
      T.smooth (fun i ↦ ψ ∘ H₀ i) :=
    hh.reg.mono fun _ hi ↦ hi.post hψ
  have ha {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
      Grade W 0 false (T.get (fun i ↦ ψ ∘ H₀ i)) :=
    Grade.plain (Poly.lim ((hψ.continuous.tendsto a).comp ht)) W
  intro n
  induction n generalizing φ with
  | zero => exact ⟨hs hφ,ha hφ⟩
  | succ n ih =>
    refine Bound.grow (hs hφ) (ha hφ) fun v ↦ ?_
    have hd : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (by simpa using hφ)
    apply ((ih hd).mul (hh.next v n)).congr
    filter_upwards [hh.reg,T.source] with i hi hq
    filter_upwards [hi.eventually_nhds,patch hq] with z hz hz'
    exact (dir_post hφ hz hz' v).symm

omit [MeasurableSpace X] in
theorem toggle_jets (h : Thin R) (hh : Jets T 0 false H₀) :
    Jets T 0 false (fun i ↦ toggle ∘ H₀ i) := by
  rcases h.split (fun i ↦ T.get H₀ i < -1) with he|he
  · apply (Jets.const T 0).congr
    filter_upwards [hh.reg,he] with i hi hi'
    filter_upwards [(show Local (d:=d) (H₀ i) (T.atPt i) from hi).self_of_nhds.continuousAt.eventually (gt_mem_nhds hi')] with z hz
    exact (toggle_zero (le_of_lt hz)).symm
  rcases h.split (fun i ↦ 0 < T.get H₀ i) with he'|he'
  · apply (Jets.const T 1).congr
    filter_upwards [hh.reg,he'] with i hi hi'
    filter_upwards [(show Local (d:=d) (H₀ i) (T.atPt i) from hi).self_of_nhds.continuousAt.eventually (lt_mem_nhds hi')] with z hz
    exact (toggle_one (show -(1/2) ≤ H₀ i z by linarith [show 0 < H₀ i z from hz])).symm
  obtain ⟨a,_,ht⟩ := h.compact (a:=T.get H₀) (isCompact_Icc (a:=(-1:ℝ)) (b:=0))
    ((he.and he').mono fun _ h ↦ ⟨le_of_not_gt h.1,le_of_not_gt h.2⟩)
  exact post_jets hh ht toggle_smooth

end Rays

end RobustWave
