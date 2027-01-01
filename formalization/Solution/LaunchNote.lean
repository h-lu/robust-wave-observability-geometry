module

public import Solution.LaunchReady

/-! Promotion of masked translated columns to smooth admissible central fields. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan.Launch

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
variable {D : Modes hB 1} {M T N α : ℝ} {j : ℕ}
variable (Z : Launch D Y M T P₀ j)
local notation "A₀" => Z.L.guide
local notation "E₀" => Z.entry
local notation "C₀" => chartAt (Vec (d+1)) Z.L.guide.p


structure Issued {α : ℝ} (p₀ : Fuel) : Prop where
  rung : Rung j α p₀.N p₀
  grade : 16 ≤ j
  good : Z.Ready p₀.N
  safe : ∀ i, α ≤ ((E₀).Z i).gap

variable {Z} (h : Z.Issued (α:=α) p₀)

theorem mul_field (i : Fin (E₀).k) (t N : ℝ) :
    fixed r * cutSpace (E₀).χ (((E₀).Z i).part Y P₀.factor N) t =
      cutSpace (E₀).χ (((E₀).Z i).wave Y N) t := by
  ext z
  have he := congrFun (((E₀).Z i).mul_part Y P₀.factor N) (z.1-t,z.2)
  simp only [Pi.mul_apply,fixed] at he
  simp only [cutSpace,delayed,Pi.mul_apply,fixed,←he]
  ring

def Issued.note (h : Z.Issued (α:=α) p₀) (i : Fin (E₀).k) {t : ℝ} (ht : t ∈ J P₀.b) :
    P₀.Note p₀ where
  a := (E₀).a
  f := cutSpace (E₀).χ (((E₀).Z i).part Y P₀.factor p₀.N) t
  e := delayed t (((E₀).Z i).source Y p₀.N)
  reg := cut_reg (E₀).reg (((E₀).Z i).part_reg Y P₀.factor p₀.N) _
  smooth := delayed_reg (((E₀).Z i).source_smooth Y _) _
  wall := by
    rw [mul_field]
    let C := (E₀).Z i
    have he : Equation B p₀.N (C.wave Y p₀.N) (C.source Y p₀.N) := C.residual Y _
    exact (he.delayed (C.regular Y _) t).congr hB (cut_reg (E₀).reg (C.regular Y _) t)
      (delayed_reg (C.source_smooth Y _) t) (fun u q hq ↦ (E₀).exactOn i p₀.N (u-t) q hq)
  support z hz := by
    have ha : ¬ (E₀).χ =ᶠ[𝓝 z.2] 0 := by
      intro he
      apply hz
      filter_upwards [continuousAt_snd.eventually he] with w hw
      rw [cutSpace,Pi.mul_apply,fixed,hw,Pi.zero_apply,zero_mul,Pi.zero_apply]
    have hc := (E₀).close _ ha
    exact ⟨hc.1,(h.rung.weights hc.2).1⟩
  wave k hk L hl := by
    rw [mul_field]
    exact (h.good.norms i k (h.rung.orders hk) L hl t ht).1
  tail k hk L hl z hz := by
    apply ((h.good.norms i k (h.rung.orders hk) L hl t ht).2 z hz).trans
    have hp := p₀.lpos.trans_le p₀.amplifies
    gcongr
    rw [h.rung.level,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (h.safe i) hp.le)

end Recovery.Compass.Plan.Launch

end RobustWave
