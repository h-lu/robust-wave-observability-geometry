module

public import Solution.CostHessian

/-! An input tangent forces a nonzero ray and determines its radial component. The first covector is nonzero. -/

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


namespace Flight
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Controlled.normal (h : A.Controlled (spatial d j) C)
    (ht : SmAt τ (temporal d j))
    (hτ : Transfers τ (2*C) j.1.1 j.2.1)
    (hz : together A.action τ j = 0)
    (hv : Light B p j.1.2 (srcCov (fderiv ℝ (together A.action τ) j)) v) :
    A.Regular (spatial d j) ∧ A.fx (spatial d j) v ∈ J 1 ∧
      fderiv ℝ τ (temporal d j) (1,0) = A.len (spatial d j) * A.fx (spatial d j) v := by
  let a := spatial d j
  have hc := h.2.1.close
  have h₁ := hv.2
  rw [together_src (hc.reg hB) ht,hc.df hB] at h₁
  simp only [map_zero,zero_sub] at h₁
  have hd : fderiv ℝ τ (temporal d j) (1,0) = gForm B p a.1 (A.startV a) v :=
    neg_add_eq_zero.mp h₁ |>.symm
  have hr : A.Regular a := by
    refine ⟨h.2.1,?_⟩
    by_contra! hn
    have he := le_antisymm hn (A.len_nonneg _)
    have hs : A.startV a = 0 := by
      by_contra hne
      have hp := gForm_pos B hc.sources.1 hne
      rw [hc.start_energy,←hc.len_sq] at hp
      change 0 < A.len a ^ 2 at hp
      simp [he] at hp
    rw [hs,map_zero,zero_apply] at hd
    have he' : A.len a ^2/2 + τ (j.1.1,j.2.1) = 0 := by
      rw [hc.len_sq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hz
    exact hn.not_gt (hτ _ (A.len_nonneg _) he' 0 (by simp [J]) (by rw [mul_zero]; exact hd)).1
  have hF : A.fx a v ∈ J 1 := by
    have hh := metric_nn B hc.sources.1 (A.tranX a v)
    rw [(hr.transverse_x hv.1).2] at hh
    exact abs_le.mp (by nlinarith [sq_abs (A.fx a v),abs_nonneg (A.fx a v)])
  rw [hr.left,map_smul,smul_apply,smul_eq_mul] at hd
  exact ⟨hr,hF,hd⟩

theorem Controlled.nonzero (h : A.Controlled (spatial d j) C)
    (ht : SmAt τ (temporal d j))
    (hτ : Transfers τ (2*C) j.1.1 j.2.1) (hz : together A.action τ j = 0) :
    srcCov (fderiv ℝ (together A.action τ) j) ≠ 0 := by
  intro hn
  obtain ⟨v,hv⟩ := exists_unit B h.2.1.close.sources.1 (by have := hB.1; omega)
  obtain ⟨hr,-⟩ := h.normal hB ht hτ hz (v:=v) ⟨hv,by rw [hn]; rfl⟩
  have he := DFunLike.congr_fun hn (0,A.nx (spatial d j))
  rw [together_src (h.2.1.close.reg hB) ht,hr.action_df hB,hr.df hB] at he
  dsimp only at he
  have hv' : A.fx (spatial d j) (A.nx (spatial d j)) = 1 := hr.nx
  rw [map_zero,zero_sub,hv',show ((0:ℝ),(0:ℝ)) = (0:ℝ × ℝ) from rfl,map_zero,
    zero_apply] at he
  linarith [hr.2]
end Flight

end Rays

end RobustWave
