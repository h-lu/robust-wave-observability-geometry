module

public import Solution.PullTrial

/-! Directional derivatives of the comparison cost paid for a moving trial. -/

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

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {σ : E₀ → ℝ} {Y : E₀ → Site d} {z₀ w₀ : E₀}
  {Z W : Site d} {c : ℝ}


def firstPaid (a : Site d) (q : Jet d) (h t c : ℝ) (u : Site d) :=
  q (c • a,u) - -4*h*t*c

def secondPaid (a k : Site d) (q : Jet d) (G : TwoForm (Joint d)) (h c : ℝ) (u : Site d) :=
  G (c • a,u) (c • a,u) + q (-(c^2 • k),0) - -4*h*c^2

theorem charge_along (z : Site d) (v : Vec d)
    (hf : SmAt φ (alongArc B p z v σ Y z₀))
    (hs : Along σ z₀ w₀ c 0) (hy : ContDiffAt ℝ 2 Y z₀)
    (hl : fderiv ℝ (fun y ↦ fderiv ℝ Y y w₀) z₀ w₀ = 0) (h : ℝ) :
    let j := alongArc B p z v σ Y z₀
    let q := fderiv ℝ φ j
    let G := fderiv ℝ (fderiv ℝ φ) j
    let a := speedAt B p z v (σ z₀)
    let u := fderiv ℝ Y z₀ w₀
    Along (charge B p z v φ h σ Y) z₀ w₀ (firstPaid a q h (σ z₀) c u)
      (secondPaid a (kick B p z.2 v) q G h c u) := by
  have hc : ContDiffAt ℝ 2 (alongArc B p z v σ Y) z₀ :=
    (((arc_reg B p z v).of_le (by simp)).contDiffAt.comp z₀ hs.reg).prodMk hy
  have hd : ContDiffAt ℝ 2 φ (alongArc B p z v σ Y z₀) := hf.of_le (by simp)
  have he := (hd.comp z₀ hc)
  have hh := (alongArc_df B p z v (hs.reg.differentiableAt (by norm_num))
    (hy.differentiableAt (by norm_num)) w₀).trans (by rw [hs.first])
  have h₁ := DFunLike.congr_fun (fderiv_comp z₀ (hd.differentiableAt (by norm_num))
    (hc.differentiableAt (by norm_num))) w₀
  have h₂ := c2_chain hd hc w₀ w₀
  rw [ContinuousLinearMap.comp_apply,hh] at h₁
  rw [c2_second hd,alongArc_second B p z v hs hy hl,hh] at h₂
  exact (Along.mk he h₁ h₂).sub (gain_along hs h)

def station (a : Site d) (q : Jet d) (h t : ℝ) := q (a,0) + 4*h*t

theorem station_of_min (hf : SmAt φ (arc B p z v t,Z))
    (hm : IsLocalMin (charge B p z v φ h id (fun _ ↦ Z)) t) :
    station (speedAt B p z v t) (fderiv ℝ φ (arc B p z v t,Z)) h t = 0 := by
  have he : Along (@id ℝ) t 1 1 0 :=
    ⟨contDiffAt_id,by simp,by simp⟩
  have ha := charge_along (B:=B) (p:=p) (Y:=fun _ ↦ Z) z v hf he contDiffAt_const (by simp) h
  have hh := ha.first
  rw [hm.fderiv_eq_zero] at hh
  simpa [station,firstPaid,alongArc,sub_eq_add_neg] using hh.symm

end Rays

end RobustWave
