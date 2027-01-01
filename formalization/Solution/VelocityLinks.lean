module

public import Solution.PairedTangent

/-! Exact transfer from every unit input tangent to a nondegenerate unit output tangent on the real metric. -/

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

theorem Regular.flex (h : A.Regular (spatial d j)) (ht : SmAt τ (temporal d j))
    (hw : gForm B p j.2.2 w w = 1) (hf : A.fy (spatial d j) w = b)
    (hz : e ≠ 0) (hs : b^2+e^2=1)
    (ho : fderiv ℝ τ (temporal d j) (0,1) = -A.len (spatial d j)*b) :
    Flex B p j.2.2 (dstCov (fderiv ℝ (together A.action τ) j)) w := by
  let a := spatial d j
  let u := A.ny a - b • w
  have h₁ : gForm B p j.2.2 w u = 0 := by
    rw [show u = _ from rfl,map_sub,gForm_symm B _ _ w _,map_smul,hw]
    change A.fy (spatial d j) w - b • (1:ℝ) = 0
    simp [hf]
  have h₂ : A.fy a u = 1-b^2 := by
    have hyy : A.fy a (A.ny a) = 1 := h.ny hB
    rw [show u = _ from rfl,map_sub,hyy,map_smul,smul_eq_mul]
    change _ - b*A.fy (spatial d j) w = _
    rw [hf,sq]
  refine ⟨⟨hw,?_⟩,u,h₁,?_⟩
  · rw [together_dst (h.1.close.reg hB) ht,h.action_df hB,h.df hB]
    dsimp only
    rw [hf,map_zero,sub_zero,ho,neg_mul,add_neg_cancel]
  rw [together_dst (h.1.close.reg hB) ht,h.action_df hB,h.df hB]
  dsimp only
  rw [map_zero,sub_zero,show ((0:ℝ),(0:ℝ)) = (0:ℝ × ℝ) from rfl,map_zero,add_zero]
  have hy : 0 < A.fy a u := by rw [h₂]; nlinarith [sq_pos_of_ne_zero hz]
  exact (mul_pos h.2 hy).ne'

theorem Controlled.links (h : A.Controlled (spatial d j) C)
    (ht : SmAt τ (temporal d j))
    (hτ : Transfers τ (2*C) j.1.1 j.2.1) (hz : together A.action τ j = 0) :
    Links B p j (fderiv ℝ (together A.action τ) j)
      (fderiv ℝ (fderiv ℝ (together A.action τ)) j) := by
  intro v hv
  obtain ⟨hr,ha,he⟩ := h.normal hB ht hτ hz hv
  have hh : A.len (spatial d j)^2/2+τ (j.1.1,j.2.1) = 0 := by
    rw [hr.1.close.len_sq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hz
  obtain ⟨-,b,e,l,hz',hs,ho,hi⟩ := hτ _ hr.2.le hh _ ha he
  obtain ⟨w,hw,hf,hl⟩ := h.align hB hr.2 hv.1 (Real.sqrt_nonneg _) (side_sq ha) b e hs
  refine ⟨w,l,hr.flex hB ht hw hf hz' hs ho,?_⟩
  rw [hr.action_value hB ht,hf]
  change (_ + (b - l*A.fx (spatial d j) v)^2) +
    fderiv ℝ (fderiv ℝ τ) (j.1.1,j.2.1) (l,1) (l,1) < 0
  unfold side at hi
  linarith only [hi,hl l]

end Flight

end Rays

end RobustWave
