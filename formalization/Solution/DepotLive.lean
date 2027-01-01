module

public import Solution.DepotCenters

/-! On every nonzero column germ, compare the center amplitude with the largest weight at the sample. The gain is strict on the cutoff annulus. -/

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


def Live (p₀ : Fuel) (w : ℕ) (J₀ : ℝ) (q₀ : ℝ × X) (flag : Bool)
    (i : ColumnIndex d) (q : ℝ × X) := ¬ U.column p₀ w J₀ q₀ flag i =ᶠ[𝓝 q] 0

variable {U} {flag : Bool} {i : ColumnIndex d}
namespace Center
variable (h : U.Center J₀ q₀) (ht : U.Room p₀.μ) (hw : 4 ≤ w)
  (hc : U.Live p₀ w J₀ q₀ flag i q)
include h ht hw hc

theorem reach :
    q ∈ U.P.outer ∧ dist (U.atChart q) (U.atChart q₀) ≤ (U.freq J₀)⁻¹ ∧
    0 < G.depth q ∧ J₀ ≤ 2*G.level q ∧ G.level q ≤ 4*J₀ := by
  obtain ⟨hq,hd,_⟩ := (h.exposure ht hw).live (w₀:=flag) (i:=i) hc
  exact ⟨hq,hd,h.nearby hq hd⟩

variable (hr : -(p₀.width w J₀)⁻¹ ≤ r q.2)
include hr

theorem control :
    dist (U.atChart q) (U.atChart q₀) ≤ U.P.K*(|q.1-q₀.1|+(p₀.width w J₀)⁻¹) ∧
    U.P.c*(q.1-q₀.1)^2-U.P.K*(p₀.width w J₀)⁻¹ ≤ G.depth q-G.depth q₀ := by
  obtain ⟨hd,hf⟩ := (h.exposure ht hw).control (i:=i) (w₀:=flag) hc hr
  refine ⟨by rw [dist_eq_norm]; exact hd,?_⟩
  change U.C.F (U.atChart q) ≤ U.C.F (U.atChart q₀) - U.P.c*(q.1-q₀.1)^2 +
    U.P.K*(p₀.width w J₀)⁻¹ at hf
  rw [h.active,atChart,U.P.face_eq (h.reach ht hw hc).1] at hf
  linarith [G.bound U.f U.member q]

theorem compare : G.side p₀.l q₀ ≤ exp 1 * G.side p₀.l q := by
  have hh := h.reach ht hw hc
  apply compare_value
  apply h.band.score (.inr ⟨rfl,rfl⟩) (h.close hh.1 hh.2.1) p₀.lpos
  apply ht.score hw h.band.2.1
  have ht' := mul_le_mul_of_nonneg_right (le_max_left U.P.K U.L)
    (inv_pos.mpr (p₀.width_pos h.band.2.1 w)).le
  linarith only [ht',(h.control ht hw hc hr).2,mul_nonneg U.P.pos.le (sq_nonneg (q.1-q₀.1))]

theorem annulus (hd : (U.freq J₀)⁻¹/2 ≤ dist (U.atChart q) (U.atChart q₀)) :
    G.side p₀.l q₀ ≤ exp (-U.slope*p₀.l*J₀) * G.side p₀.l q := by
  have hh := h.reach ht hw hc
  have hg := h.control ht hw hc hr
  rw [freq_inv] at hd
  exact compare_fall p₀.lpos <| h.band.drop (h.close hh.1 hh.2.1) (U.top q₀ h.outer)
    U.drop_pos (gain_depth h.band.pos U.P.pos U.P.scale U.pos
      (ht.wide_le hw h.band.2.1).1 (ht.gain_bound hw h.band.2.1) (hd.trans hg.1) hg.2)

end Center


end Depot

end Rays

end RobustWave
