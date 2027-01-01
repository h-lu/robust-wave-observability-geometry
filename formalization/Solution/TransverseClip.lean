module

public import Solution.WKBTransport
public import Solution.TransportSeries

/-! Transverse support is preserved under profile differentiation and transport, at every order. -/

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


open Packet (clip bump_in bump_out clip_reg)

def cut (y : Site d) := clip y.1 * clip y.2

theorem cut_reg (d : ℕ) : Sm (cut (d := d)) :=
  (clip_reg.comp contDiff_fst).mul (clip_reg.comp contDiff_snd)

theorem cut_in (hy : ‖y‖ ≤ 1/2) : cut y = 1 := by
  rw [Prod.norm_def,max_le_iff] at hy
  rw [cut,bump_in hy.1,bump_in hy.2,one_mul]

theorem cut_out (hy : 1 ≤ ‖y‖) : cut y = 0 := by
  rw [Prod.norm_def,le_max_iff] at hy
  rcases hy with h|h
  · rw [cut,bump_out h,zero_mul]
  · rw [cut,bump_out h,mul_zero]

def Narrow (A : Profile d) := ∀ Y, 1 < ‖Y.2.2‖ → A Y = 0

theorem D_narrow (hA : Narrow A) (u : Site d) : Narrow (T.D u A) := by
  intro Y hY
  have hh : A =ᶠ[𝓝 Y] 0 :=
    (isOpen_lt continuous_const continuous_snd.snd.norm).eventually_mem
      (show Y ∈ {x : Env d | 1 < ‖x.2.2‖} from hY) |>.mono fun x h ↦ hA x h
  simp [D,δ,hh.fderiv_eq]

theorem res_narrow (hA : Narrow A) : Narrow (T.res A) := by
  intro Y hY
  simp [res, hA Y hY,T.D_narrow hA _ Y hY,T.D_narrow (T.D_narrow hA _) _ Y hY]

theorem solve_narrow (hA : Narrow A) : Narrow (T.solve 0 A) := by
  intro Y hY
  have he : prim (T.integrand A) (T.stop Y) = 0 := by
    apply prim_vanish
    intro t
    rw [integrand,hA _ (show 1 < ‖(T.visit (T.origin Y,t)).2.2‖ from hY),zero_div,zero_mul]
  rw [solve,Function.comp_apply,solution,he,Pi.zero_apply,zero_add,mul_zero]

def amp (j : ℕ) : Profile d := (fun A ↦ T.solve 0 (T.res A))^[j] (T.solve cut 0)

theorem amp_zero : T.amp 0 = T.solve cut 0 := rfl

theorem amp_succ (j : ℕ) : T.amp (j+1) = T.solve 0 (T.res (T.amp j)) :=
  Function.iterate_succ_apply' _ _ _

theorem amp_reg (j : ℕ) : Sm (T.amp j) := by
  induction j with
  | zero => exact T.solve_reg (cut_reg _) contDiff_const
  | succ j ih =>
    rw [T.amp_succ]
    exact T.solve_reg contDiff_const (T.res_reg ih)

theorem amp_narrow (j : ℕ) : Narrow (T.amp j) := by
  induction j with
  | zero =>
    intro Y hY
    rw [T.amp_zero,T.solve_zero,cut_out hY.le,mul_zero]
  | succ j ih =>
    rw [T.amp_succ]
    exact T.solve_narrow (T.res_narrow ih)


end Tube

end Rays.Waves

end RobustWave
