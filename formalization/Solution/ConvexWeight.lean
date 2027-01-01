module

public import Solution.PencilNeighborhood

/-! A normalized exponential preserves the first jet. The strict null test controls the cubic term even when the normal is characteristic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

def boost (L t : ℝ) := L⁻¹ * expTest L t

theorem boost_reg (L : ℝ) : ContDiff ℝ ∞ (boost L) :=
  contDiff_const.mul (expTest_smooth L)

theorem boost_d {L : ℝ} (hL : 0 < L) : deriv (boost L) 0 = 1 := by
  unfold boost
  rw [deriv_const_mul_field,expTest_deriv,mul_zero,Real.exp_zero,one_mul,inv_mul_cancel₀ hL.ne']

theorem boost_dd {L : ℝ} (hL : 0 < L) : deriv (deriv (boost L)) 0 = L := by
  unfold boost
  rw [deriv_const_mul_field',deriv_const_mul_field,expTest_second]
  field_simp

theorem convexify {r q α : ℝ} (h : 0 < q + α*r) :
    ∃ L : ℝ, 0 < L ∧ 0 < L*r^2 + q - α*r := by
  by_cases hr : r = 0
  · exact ⟨1,one_pos, by simpa [hr] using h⟩
  have hp := sq_pos_of_ne_zero hr
  refine ⟨(|α*r-q|+1)/r^2, by positivity,?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  linarith [le_abs_self (α*r-q)]

theorem weight (hB : Admissible B) (ha : Reg d a) (h0 : a z = 0)
    (hl : Lit B a z) (hn : fderiv ℝ (localField z.2 a) (coord (d := d) z.2 z) ≠ 0) :
    ∃ (φ : ℝ × X → ℝ) (O : Set (ℝ × X)) (β c K : ℝ),
      O ∈ 𝓝 z ∧ Positive B O φ β c K ∧ φ z = 0 ∧ (∀ x, a x < 0 → φ x < 0) ∧
      (Inward B a z → Inward B φ z) := by
  let p := z.2
  let w := coord (d := d) p z
  let u := localField (d := d) p a
  let v := dir B p a z
  have hw : u w = 0 := by simpa [u,w,p,localField,coord] using h0
  have hs : z.2 ∈ (chartAt (Vec d) p).source := mem_chart_source _ _
  have hu : ContDiffAt ℝ 2 u w := smooth_preferred (ha z)
  obtain ⟨α,hα⟩ := light_pos hl hB (mem_chart_target _ _) hu
  have hv := hα v (dir_nonzero B ha hn)
  rw [show v = dir B p a z from rfl,cone_dir B ha hs] at hv
  obtain ⟨L,hL,hh⟩ := convexify hv
  let φ := boost L ∘ a
  let β := α + box B φ z / 2
  have hφ : Reg d φ := (contMDiff_iff_contDiff.mpr (boost_reg L)).comp ha
  have he : fderiv ℝ (localField p φ) w = fderiv ℝ u w := by
    apply ContinuousLinearMap.ext
    intro x
    change fderiv ℝ (boost L ∘ u) w x = _
    rw [post_deriv ((boost_reg L).contDiffAt.of_le (by simp)) hu,hw,boost_d hL,one_mul]
  have hhess (x : ℝ × Vec d) : hess B p (localField p φ) w x x =
      L * (fderiv ℝ u w x)^2 + hess B p u w x x := by
    change hess B p (boost L ∘ u) w x x = _
    rw [post_hess B p ((boost_reg L).contDiffAt.of_le (by simp)) hu,hw,boost_d hL,boost_dd hL,one_mul]
  have hb : β - box B φ z / 2 = α := add_sub_cancel_right _ _
  have hp (x : ℝ × Vec d) (hx : x ≠ 0) : 0 < form B p β φ z x := by
    rw [form,hb,hhess,add_assoc]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hL.le (sq_nonneg _)) (hα x hx)
  have hc : 0 < cubic B β φ z := by
    rw [cubic,hb,quad_chart hB hφ hφ hs,← cone_dir B hφ hs,dir_congr B hφ ha he,
      cone_dir B ha hs,hhess]
    change 0 < L * (fderiv ℝ (localField p a) (coord (d := d) p z) (dir B p a z))^2 + _ - _
    rw [self_dir B ha hs]
    exact hh
  obtain ⟨O,hO,c,K,hP⟩ := positive_near hB hφ hp hc
  refine ⟨φ,O,β,c,K,hO,hP,by simp [φ,h0,boost],fun x hx ↦
    mul_neg_of_pos_of_neg (inv_pos.mpr hL) (expTest_negative hL hx),?_⟩
  intro hi ρ hρ
  exact (DFunLike.congr_fun he _).trans_lt (hi ρ hρ)
end Lorentz

end RobustWave
