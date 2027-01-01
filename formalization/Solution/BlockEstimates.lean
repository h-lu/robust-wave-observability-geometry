module

public import Solution.ChordLength

/-! Uniform quadratic metric error of the diagonal blocks and of the mixed transport map. -/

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


variable [IsManifold (Iₑ d) ∞ X] in
theorem metric_nn (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target) (v : Vec d) :
    0 ≤ gForm B p x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (gForm_pos B hx hv).le

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


def Controlled (A : Flight B p x) (a : Phase d) (C : ℝ) : Prop :=
  0 < C ∧ A.ValidPair a ∧
  (∀ v, |A.firstError a v v| ≤ C * A.len a ^ 2 * gForm B p a.1 v v) ∧
  (∀ v, |A.lastError a v v| ≤ C * A.len a ^ 2 * gForm B p a.2 v v) ∧
  ∀ v, |A.moveError a v v| ≤ C * A.len a ^ 2 * gForm B p a.1 v v

variable {C D : ℝ}
variable [IsManifold (Iₑ d) ∞ X]

theorem Controlled.mono (h : A.Controlled a C) (he : C ≤ D) : A.Controlled a D := by
  have hm (z) (hz : z ∈ (chartAt (Vec d) p).target) (v) :
      C * A.len a ^ 2 * gForm B p z v v ≤ D * A.len a ^ 2 * gForm B p z v v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (metric_nn B hz v)
  exact ⟨h.1.trans_le he,h.2.1,fun v ↦ (h.2.2.1 v).trans (hm _ h.2.1.close.sources.1 v),
    fun v ↦ (h.2.2.2.1 v).trans (hm _ h.2.1.close.sources.2 v),
    fun v ↦ (h.2.2.2.2 v).trans (hm _ h.2.1.close.sources.1 v)⟩

variable (hB : Admissible B)
include hB

theorem Prepared.control (h : A.Prepared y) :
    ∃ C > (0:ℝ), ∀ᶠ a in 𝓝 (y,y), A.Controlled a C := by
  have hs := h.near.mono fun _ hz ↦ And.intro hz.start_zero (hz.start_surj hB)
  have he := h.near.mono fun _ hz ↦ And.intro hz.end_zero (hz.end_surj hB)
  have ht : ∀ᶠ a in 𝓝 (y,y), A.ValidPair a := h.2.2.eventually_nhds
  obtain ⟨K₁,h₁,H₁⟩ := diagonal_bound (ht.mono fun _ ha ↦ ha.first_radial hB) hs
  obtain ⟨K₂,h₂,H₂⟩ := diagonal_bound (ht.mono fun _ ha ↦ ha.last_radial hB) he
  obtain ⟨K₃,h₃,H₃⟩ := diagonal_bound (ht.mono fun _ ha ↦ ha.move_rad hB) hs
  obtain ⟨M,hM,hg⟩ := local_lower hB (p:=p) (x:=y) h.1.start
  obtain ⟨R,hR,hr⟩ := h.chord_sq hB
  let K := K₁+K₂+K₃
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < K * R * M := by positivity
  refine ⟨_,hc,?_⟩
  filter_upwards [ht,H₁,H₂,H₃,continuousAt_fst.eventually hg,continuousAt_snd.eventually hg,hr]
    with a ha hA hL hP hx hy hD
  have hh {k} {T : TwoForm (Vec d)} (hd : ‖T‖ ≤ k * ‖a.2 - a.1‖^2) (hk' : k ≤ K)
      {z : Vec d} (hz : ∀ v, ‖v‖^2 ≤ M * gForm B p z v v) (v : Vec d) :
      |T v v| ≤ K * R * M * A.len a ^ 2 * gForm B p z v v := by
    rw [←Real.norm_eq_abs]
    refine (T.le_opNorm₂ v v).trans ?_
    rw [mul_assoc,←sq]
    have hh := hd.trans (mul_le_mul hk' hD (sq_nonneg _) hk.le)
    exact (mul_le_mul hh (hz v) (sq_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
  exact ⟨hc,ha,hh hA (by unfold K; linarith) hx,hh hL (by unfold K; linarith) hy,
    hh hP (by unfold K; linarith) hx⟩

end Flight

end Rays

end RobustWave
