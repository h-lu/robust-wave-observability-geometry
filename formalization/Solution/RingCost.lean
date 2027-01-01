module

public import Solution.RingRatio

/-! A missed open ball supplies the required sequence for either observation cost, with unrestricted normal measurement in the energy version. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

open Metric Trial
variable {Ω : Set (Vec d)} {σ θ η r : ℝ} {W : Set (ℝ × Vec d)}

theorem missed_sequence (hΩ : SmoothDomain Ω) (hp : 0 < P) (b : ℝ)
    (hr : 0 < r) (ho : ball a r ⊆ Ω)
    (hσ : σ = 1 ∨ σ = -1) (hη : 0 < η) :
    ∃ Λ c : ℝ, 0 < Λ ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ f V, Attenuated hΩ b σ P η Λ c (ball a r) n f V := by
  let i : Fin d := ⟨0,by have := hΩ.1; omega⟩
  let j : Fin d := ⟨1,by have := hΩ.1; omega⟩
  have hij : i ≠ j := by simp [i,j]
  let L := min 1 (r/18)
  have hL : 0 < L := by unfold L; positivity
  have hs : active i a L ⊆ ball a r := by
    intro y hy
    refine mem_ball.mpr ((active_dist hL hy).trans_lt ?_)
    linarith [show L ≤ r/18 from min_le_right _ _]
  obtain ⟨Λ,K,c,hΛ,_,hc,h⟩ :=
    annular_size hΩ hp hL (min_le_left _ _) hij (hs.trans ho) b hσ hη
  refine ⟨Λ,c,hΛ,hc,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨B,M,D,p,u,H,_,he⟩ := hn
  obtain ⟨w,hw,hw'⟩ := H.trajectory hL b hΩ hs ho
  have hf := H.spun_reg hL i a b
  refine ⟨w,select (σ*(Λ*(n:ℝ)^3)) (η*(Λ*(n:ℝ)^3)) (spun i a b L u),hw',
    (select_meas _ _ hf).aestronglyMeasurable,
    select_period _ _ hf (spun_period H.repeats _ _ _ _),
    Eventually.of_forall (fun z ↦ clip_band (by positivity) _ _),?_⟩
  rw [hw]
  exact he

theorem missed_costs (hΩ : SmoothDomain Ω) (hp : 0 < P) (hb : 0 < b)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hσ : σ = 1 ∨ σ = -1)
    (hr : 0 < r) (ho : ball a r ⊆ Ω)
    (hw : RelOpen (J b ×ˢ (flat Ω).D) W) (hd : Disjoint W (J b ×ˢ ball a r))
    (G : Set (ℝ × Vec d)) :
    CostLower Ω b θ σ P (fun V ↦ price (XEstimate (flat Ω) b W (scalar V))) ∧
    CostLower Ω b θ σ P (fun V ↦ price (EEstimate (flat Ω) b W G (scalar V))) := by
  obtain ⟨η,hη,hfit⟩ := Trial.tolerance hθ
  obtain ⟨Λ,c,hΛ,hc,h⟩ := missed_sequence hΩ hp b hr ho hσ hη.1
  exact cost_of_sequence hΩ hp hb hθ hσ ho hw hd G hη.1 hfit hΛ hc h

end Layers

end RobustWave
