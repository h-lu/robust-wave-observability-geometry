module

public import Solution.Heights

/-! Both time orientations of a spatial height give curved sides with transverse incidence. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {F₁ F₂ : ℝ × X → ℝ} {A₁ A₂ : Finset (ℝ × X → ℝ)} {C₀ : Set (ℝ × X)}
variable {lo hi : ℝ} {x₀ x₁ : X}
  {D₀ D₁ D₂ : X → ℝ} {Q₀ Q₁ : Finset (X → ℝ)}


def incline {Y : Type*} (f : Y → ℝ) (s : ℝ) (z : ℝ × Y) := f z.2 - s*z.1

theorem incline_reg (h : SmAt ρ z.2) (s : ℝ) : SmAt (incline ρ s) z :=
  (h.comp z contDiffAt_snd).sub (contDiffAt_const.mul contDiffAt_fst)

theorem incline_along (h : SmAt ρ z.2) (s : ℝ) (u : Site d) :
    Along (incline ρ s) z u (fderiv ℝ ρ z.2 u.2 - s*u.1)
      (fderiv ℝ (fderiv ℝ ρ) z.2 u.2 u.2) := by
  have hh := along_linear (ContinuousLinearMap.snd ℝ ℝ (Vec d)) (x:=z) h u
  exact (hh.sub ((Along.time z u).const_mul s)).eq rfl (by simp)

theorem incline_value (h : SmAt ρ z.2) (s : ℝ) (B : Body d X) (p : X) (v : Vec d) :
    TestValue B p z.2 (fderiv ℝ (incline ρ s) z)
      (fderiv ℝ (fderiv ℝ (incline ρ s)) z) v = spaceHess B p z.2 ρ v v := by
  have ht := incline_along (z:=z) h s (nullV v)
  have hh := ht.second
  rw [c2_second ht.reg] at hh
  rw [TestValue,hh,(incline_along h s _).first,kick,spaceHess]
  simp [nullV]

theorem Roof.incline (h : Roof B p ρ z.2)
    (hx : z.2 ∈ (chartAt (Vec d) p).target) (hs : s^2=1) :
    Strong B p False (incline ρ s) z := by
  obtain ⟨hr,v,hu,hv,⟨w,hw,hh⟩,ht,hc⟩ := h
  have hn : s ≠ 0 := by intro h'; simp [h'] at hs
  refine ⟨incline_reg hr _,hx,fun h' ↦ h'.elim,s • v,
    ⟨⟨⟨?_,?_⟩,w,?_,?_⟩,?_⟩,?_⟩
  · simp [hu,←sq,hs]
  · rw [(incline_along hr s _).first]
    simp [hv]
  · simp [hw]
  · rw [(incline_along hr s _).first]
    simpa using hh
  · rw [incline_value hr]
    simpa only [bend,hs,one_mul] using
      (bend_scale B p ρ z.2 v s).trans_lt (show s^2*bend B p ρ (z.2,v) < 0 by
        rw [hs,one_mul]; exact ht)
  intro hy
  obtain ⟨ψ,hψ,ho,hψ'⟩ := hc hy
  refine ⟨ψ,hψ,?_,?_⟩
  · rw [(incline_along hr s _).first]
    simpa using ho
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero hn hψ'

end Rays

end RobustWave
