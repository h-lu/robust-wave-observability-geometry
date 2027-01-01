module

public import Solution.RollCarrier

/-! The normalized derivative computes all directional derivatives of the evaluated oscillation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}
open Packet (word word_nil word_cons word_reg)
variable {η : ℝ} {J : Circle d} {F G : State d} {w : List (Site d)}


theorem roll_df (p : Knobs) (ξ : Vec d) (y₀ : Site d) (l q η : ℝ) (z u : Site d) :
    fderiv ℝ (T.roll p ξ y₀ l q η) z u =
      (0,(-sin (l*T.phi ξ z+q) * (l * δ u (T.phi ξ) z),
        cos (l*T.phi ξ z+q) * (l * δ u (T.phi ξ) z)),
        fderiv ℝ (T.place p ξ y₀) z u) := by
  have ha := (((T.phi_reg ξ).differentiable (by simp) z).hasFDerivAt.const_mul l).add_const q
  have hb := ((T.place_reg p ξ y₀).differentiable (by simp) z).hasFDerivAt
  have hh := (hasFDerivAt_const (𝕜:=ℝ) η z).prodMk ((ha.cos.prodMk ha.sin).prodMk hb)
  rw [show fderiv ℝ (T.roll p ξ y₀ l q η) z = _ from hh.fderiv]
  rfl

theorem roll_speed (hp : p.1 ≠ 0) (hc : η*l*p.1^2 = 1) (ξ : Vec d) (y₀ z u : Site d) (q : ℝ) :
    fderiv ℝ (T.roll p ξ y₀ l q η) z u = l • T.speed (T.roll p ξ y₀ l q η z) u := by
  rw [T.roll_df,speed,T.rateAt_eq]
  simp only [Prod.smul_mk,smul_eq_mul,mul_zero,roll,angle]
  rw [T.step_eq hp,smul_smul,smul_smul]
  simp only [place]
  rw [show l * (η*p.1) * p.1 = 1 by
    linear_combination hc,one_smul]
  congr 3 <;> ring

theorem spin_df (hp : p.1 ≠ 0) (hc : η*l*p.1^2 = 1) (h : Sm F)
    (ξ : Vec d) (y₀ u : Site d) (q : ℝ) :
    δ u (F ∘ T.roll p ξ y₀ l q η) = l • (T.spin u F ∘ T.roll p ξ y₀ l q η) := by
  ext z
  rw [δ,fderiv_comp _ (h.differentiable (by simp) _)
    ((T.roll_reg ..).differentiable (by simp) _),ContinuousLinearMap.comp_apply,
    T.roll_speed hp hc,map_smul]
  rfl

def turns (w : List (Site d)) (F : State d) := w.foldr T.spin F

theorem turns_reg (h : Sm F) (w : List (Site d)) : Sm (T.turns w F) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact T.spin_reg ih a

theorem turns_df (hp : p.1 ≠ 0) (hc : η*l*p.1^2 = 1) (h : Sm F)
    (ξ : Vec d) (y₀ : Site d) (q : ℝ) (w : List (Site d)) :
    word w (F ∘ T.roll p ξ y₀ l q η) =
      l^w.length • (T.turns w F ∘ T.roll p ξ y₀ l q η) := by
  induction w with
  | nil => rw [List.length_nil,pow_zero,one_smul]; rfl
  | cons a w ih =>
    rw [word_cons,ih,Select.dir_smul ((T.turns_reg h w).comp (T.roll_reg ..)),
      T.spin_df hp hc (T.turns_reg h w),smul_smul,List.length_cons,pow_succ]
    rfl

end Tube

end Rays.Waves

end RobustWave
