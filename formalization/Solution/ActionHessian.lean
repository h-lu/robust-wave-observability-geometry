module

public import Solution.PairCovariant

/-! Differentiating the first variation and the eikonal identities in the geodesic chart. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


def ValidPair (A : Flight B p x) (a : Phase d) := ∀ᶠ b in 𝓝 a, A.Close b

theorem ValidPair.close (h : A.ValidPair a) : A.Close a := h.self_of_nhds

theorem ValidPair.near (h : A.ValidPair a) : ∀ᶠ b in 𝓝 a, A.ValidPair b := h.eventually_nhds

def firstD (A : Flight B p x) := nabla B p (left d) A.startV
def lastD (A : Flight B p x) := nabla B p (right d) A.endV

def second (A : Flight B p x) (a c e : Phase d) :=
  gForm B p a.2 (A.lastD a c) e.2 - gForm B p a.1 (A.firstD a c) e.1

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem ValidPair.hessian (h : A.ValidPair a) (c e : Phase d) :
    fderiv ℝ (fderiv ℝ A.action) a c e -
      fderiv ℝ A.action a (gamma B p a.1 c.1 e.1,gamma B p a.2 c.2 e.2) =
        A.second a c e := by
  have he : (fun b ↦ fderiv ℝ A.action b e) =ᶠ[𝓝 a]
      fun b ↦ gForm B p (right d b) (A.endV b) e.2 - gForm B p (left d b) (A.startV b) e.1 :=
    h.mono fun _ hb ↦ hb.df hB e
  have hx := h.close.sources.1
  have hy := h.close.sources.2
  have h₁ := (metric_reg (π₀:=left d) hB hx h.close.start_reg
    (contDiffAt_const (c:=e.1))).differentiableAt (by simp)
  have h₂ := (metric_reg (π₀:=right d) hB hy h.close.end_reg
    (contDiffAt_const (c:=e.2))).differentiableAt (by simp)
  rw [←df_fixed ((h.close.reg hB).fderiv_right (m:=∞) (by simp)) c e,he.fderiv_eq,
    (h₂.hasFDerivAt.fun_sub h₁.hasFDerivAt).fderiv,sub_apply,
    momentum_df hB hy h.close.end_reg,momentum_df hB hx h.close.start_reg,h.close.df hB]
  change (_ + gForm B p a.2 (A.endV a) (gamma B p a.2 c.2 e.2) -
    (_ + gForm B p a.1 (A.startV a) (gamma B p a.1 c.1 e.1))) - _ = _
  exact (show ∀ u v s t : ℝ, (u + v - (s + t)) - (v - t) = u - s from
    fun _ _ _ _ ↦ by abel) _ _ _ _

theorem ValidPair.symm (h : A.ValidPair a) (c e : Phase d) :
    A.second a c e = A.second a e c := by
  rw [←h.hessian hB,←h.hessian hB,((h.close.reg hB).isSymmSndFDerivAt (by simp)).eq c e,
    hB.gamma_symm h.close.sources.1 c.1,hB.gamma_symm h.close.sources.2 c.2]

theorem half_eikonal {U : Phase d → Vec d} {π₀ : Phase d →L[ℝ] Vec d}
    (ha : π₀ a ∈ (chartAt (Vec d) p).target) (hU : SmAt U a)
    (h : A.Close a) (he : ∀ᶠ b in 𝓝 a, gForm B p (π₀ b) (U b) (U b) = 2 * A.action b)
    (c : Phase d) : gForm B p (π₀ a) (nabla B p π₀ U a c) (U a) =
      fderiv ℝ A.action a c := by
  have hh := DFunLike.congr_fun ((show (fun b ↦ gForm B p (π₀ b) (U b) (U b)) =ᶠ[𝓝 a]
    ((2:ℝ) • A.action) from he).fderiv_eq (𝕜:=ℝ)) c
  rw [metric_df hB ha hU hU,((h.reg hB).differentiableAt (by simp)).hasFDerivAt.const_smul
    (2:ℝ) |>.fderiv,smul_apply,smul_eq_mul,gForm_symm B p _ (U a)] at hh
  linarith only [hh]

theorem ValidPair.initial (h : A.ValidPair a) (c : Phase d) :
    gForm B p a.1 (A.firstD a c) (A.startV a) = fderiv ℝ A.action a c :=
  half_eikonal (π₀:=left d) (U:=A.startV) hB h.close.sources.1 h.close.start_reg h.close
    (h.mono fun _ hb ↦ hb.start_energy) c

theorem ValidPair.final (h : A.ValidPair a) (c : Phase d) :
    gForm B p a.2 (A.lastD a c) (A.endV a) = fderiv ℝ A.action a c :=
  half_eikonal (π₀:=right d) (U:=A.endV) hB h.close.sources.2 h.close.end_reg h.close
    (h.mono fun _ hb ↦ hb.end_energy hB) c

end Flight

end Rays

end RobustWave
