module

public import Solution.QuietLimit

/-! Finite speed for the exact cosine propagator and its compactly regularized waves on a body. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet WaveSpeed
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
variable (Y : Atlas B) {p : ℕ} {χ : X → ℝ} {L t : ℝ} {F : Lp (Vec n) 2 B.vol}
  {u : Core hB n} {x : X}


theorem finite_speed (i : Fin n) (hp : d+2 ≤ 2*p+2)
    (hf : resolve hB n p F = Core.embed hB n u)
    (hχ : ContMDiff Iₘ Iᵣ ∞ χ) (hu : ∀ x ∈ B.D, 0 < χ x → u.rep =ᶠ[𝓝 x] 0)
    (hL : 0 < L) (hc : ∀ x ∈ B.D, gradDot B χ χ x ≤ L^2)
    (hx : x ∈ B.D) (ht : L * |t| < χ x) :
    Y.paint i (resolve hB n p (D.orbit F t)) x = 0 := by
  have he : D.orbit F t = D.orbit F |t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,D.orbit_even]
  obtain ⟨A,ha,hae⟩ := Y.paint_op hB i (p := p) (k := 0) hp
  rw [he,← hae]
  let r (j : ℕ) := ‖resolve hB n p (D.average (window j) F 0) - Core.embed hB n u‖ ^ 2
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := ((resolve hB n p).continuous.tendsto _).comp (D.soft_initial F)
    rw [hf] at h
    simpa only [r,Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((h.sub_const (Core.embed hB n u)).norm.pow 2)
  refine zero_exterior hB ha.continuous (D.soft_limit F |t|)
    ((cutoff_reg hχ L).continuous.comp (continuous_const (y := |t|) |>.prodMk continuous_id))
    (fun _ ↦ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩) ?_ hr hx
    (smoothTransition.pos_of_pos (sub_pos.mpr ht))
  intro j
  have hh := (D.softened (window j) F p).retreat Y i u hχ hu hL hc (abs_nonneg t)
  simp only [soft_field] at hh
  simp only [hae]
  unfold r
  rwa [← (D.swing_average (window j) F).resolved_norm Y]

theorem window_speed (i : Fin n) (hp : d+2 ≤ 2*p+2)
    (hf : resolve hB n p F = Core.embed hB n u)
    (hχ : ContMDiff Iₘ Iᵣ ∞ χ) (hu : ∀ x ∈ B.D, 0 < χ x → u.rep =ᶠ[𝓝 x] 0)
    (hL : 0 < L) (hc : ∀ x ∈ B.D, gradDot B χ χ x ≤ L^2)
    (ρ : Window) (hx : x ∈ B.D) (ht : L * (|t| + ρ.rOut) ≤ χ x) :
    (D.softened ρ F p).field Y i (t,x) = 0 := by
  obtain ⟨A,_,hae⟩ := Y.paint_op hB i (p := p) (k := 0) hp
  rw [soft_field,← hae,D.map_average]
  apply integral_eq_zero_of_ae
  filter_upwards with s
  by_cases h : ρ.normed volume s = 0
  · simp [h]
  have hs : s ∈ Function.support (ρ.normed volume) := h
  rw [ρ.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  have hl : L * |t-s| < χ x :=
    (mul_lt_mul_of_pos_left ((abs_sub t s).trans_lt (by gcongr)) hL).trans_le ht
  rw [hae,D.finite_speed Y i hp hf hχ hu hL hc hx hl,smul_zero]
  rfl

end Modes

end RobustWave
