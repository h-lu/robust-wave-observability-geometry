module

public import Solution.SignalReading
public import Solution.TangentModels

/-! Matching the free rows leaves only the accumulated scalar residual. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Sensor

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Measurement Select Lorentz.Repair
open Waves (Slot)
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Directions d m} {P : Model d} {l h N t : ℝ}
variable (S : Sensor L y E) (N l : ℝ)
local notation "sl" => Lorentz.Repair.entry


theorem agrees {S : Sensor L y E} {s q : Signal d} (hh : S.input s = S.input q) (a : ℝ) :
    S.read N l (s,a) = S.read N l (q,a) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := S.kill (s-q) (by rw [map_sub,hh,sub_self])
  let w := s-q
  have hz : w.f y = 0 := congrArg Prod.fst h₁
  have hg : w.g y = 0 := congrArg Prod.fst h₂
  have hf i : L.act i w.f y = 0 := congrFun (congrArg Prod.snd h₁) i
  have hv i : L.act i w.g y = 0 := congrFun (congrArg Prod.snd h₂) i
  change S.meter N l (s,a) = S.meter N l (q,a)
  rw [←sub_eq_zero,←map_sub,Prod.mk_sub_mk,sub_self]
  change S.read N l (w,0) = 0
  apply jet_ext
  · rw [val];simp [hz]
  · intro i
    cases i <;> simp [grad,slope,hg,hf]
  intro i j
  cases i <;> cases j <;> simp [bend,curve,hz,h₃,h₄,hv,w]

theorem matches_rows {α : Type*} [Fintype α] {C : ℝ} {z : α → Signal d} {b : α → ℝ}
    {J : α → Select.Jet m} (hs : Solves C (fun i ↦ S.input (z i)))
    (he : ∀ i, J i = S.read N l (z i,b i)) (w : Signal d) :
    ∃ a : α → ℝ, ‖a‖ ≤ C * ‖S.input w‖ ∧
      synth J a = S.read N l (w,∑ i, a i * b i) := by
  obtain ⟨a,ha,hh⟩ := hs (S.input w)
  refine ⟨a,ha,?_⟩
  let H := ∑ i, a i • (z i,b i)
  have h₁ : S.input H.1 = S.input w := by
    simp only [H,Prod.fst_sum,Prod.smul_fst,map_sum,map_smul,hh]
  have h₂ : H.2 = ∑ i, a i * b i := by
    simp [H,Prod.snd_sum]
  calc
    _ = S.meter N l H := by
      simp only [H,map_sum,map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) (he i)
    _ = S.read N l (w,H.2) := agrees N l h₁ _
    _ = _ := by rw [h₂]

end Recovery.Sensor

end RobustWave
