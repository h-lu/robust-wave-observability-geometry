module

public import Solution.LayerSettings

/-! Control and smallness of the physical widths in the positive-sign preparation. All conditions hold for sufficiently large square-root frequency. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {U V Y Z m n t b X : ℝ}

variable {D k' K' : ℝ}

namespace Settings
open Axes
variable (S : Settings P r η) {Q L₀ : ℝ}

def preWidth (Q : ℝ) := S.N/Q
def crossWidth (Q : ℝ) := (Q*gap S.s)⁻¹
def preLength (Q : ℝ) := S.N*S.preWidth Q + S.crossWidth Q

theorem n_pos : 0 < (S.N:ℝ) := by exact_mod_cast S.count
theorem n_ge : 1 ≤ (S.N:ℝ) := by exact_mod_cast S.count
theorem pw_pos (hQ : 0 < Q) : 0 < S.preWidth Q := div_pos S.n_pos hQ
theorem cw_pos (hQ : 0 < Q) : 0 < S.crossWidth Q :=
  inv_pos.mpr (mul_pos hQ S.axes.gap_pos)

structure Ready (S : Settings P r η) (Q L : ℝ) : Prop where
  pos : 0 < Q
  count : (S.N:ℝ)^2 ≤ Q
  cross : S.crossWidth Q ≤ gap S.s ^ 2
  length : S.preLength Q ≤ L
  short : L ≤ r/2

theorem eventually_ready (h : 0 < L₀) (hs : L₀ ≤ r/2) :
    ∀ᶠ Q : ℝ in atTop, S.Ready Q L₀ := by
  have e : Tendsto S.preWidth atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have g := S.axes.gap_pos
  have f : Tendsto S.crossWidth atTop (𝓝 0) :=
    (tendsto_id.atTop_mul_const g).inv_tendsto_atTop
  have t : Tendsto S.preLength atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using! (e.const_mul (S.N:ℝ)).add f
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((S.N:ℝ)^2),
    f.eventually (gt_mem_nhds (pow_pos g 2)),t.eventually (gt_mem_nhds h)]
    with q hq hn hf ht
  exact ⟨hq,hn,le_of_lt hf,le_of_lt ht,hs⟩

theorem cap4 (P r : ℝ) : 4 ≤ baseCap P r := le_max_left _ _
theorem cap1 (P r : ℝ) : 1 ≤ baseCap P r := by linarith [cap4 P r]
theorem large (P r s : ℝ) : 4 ≤ fullCap P r s := (cap4 P r).trans (le_max_left _ _)

include S in
theorem quality (hR : r ≤ R) (hK : 0 < K) (he : K⁻¹ ≤ Z) (hz : Z ≤ 1)
    (hc : baseCap P r ≤ c) : Quality R K P c Z := by
  have hr := S.hr
  exact ⟨(cap1 _ _).trans hc,hr.trans_le hR,
    (inv_anti₀ hr hR).trans ((le_max_of_le_right (le_max_right _ _)).trans hc),
    hK,S.hp,(le_max_of_le_right (le_max_left _ _)).trans hc,he,hz⟩

theorem Ready.pw (H : S.Ready Q L₀) : S.preWidth Q ≤ L₀ := by
  have h := le_mul_of_one_le_left (S.pw_pos H.pos).le S.n_ge
  exact h.trans ((le_add_of_nonneg_right (S.cw_pos H.pos).le).trans H.length)

theorem Ready.cw (H : S.Ready Q L₀) : S.crossWidth Q ≤ L₀ :=
  (le_add_of_nonneg_left (mul_pos S.n_pos (S.pw_pos H.pos)).le).trans H.length

theorem Ready.switch (H : S.Ready Q L₀) (hR : r ≤ R) (hd : |d| = 1) :
    Run R d P (Q^2) (η*Q^2) (S.crossWidth Q) 0
      (incoming S.s S.t P R Q) (outgoing S.s S.t P (R+d*S.crossWidth Q) Q) := by
  have g := S.axes.gap_pos
  have hz := S.axes.gap_le
  have hQ := H.pos
  have h0 := S.hr.trans_le hR
  have h1 : Q⁻¹ ≤ S.crossWidth Q := by
    unfold crossWidth
    exact (inv_anti₀ (by positivity) (mul_le_of_le_one_right hQ.le hz))
  have h₂ := S.quality hR hQ (h1.trans H.cross) (by nlinarith) le_rfl
  exact S.axes.switch ⟨h0,S.cw_pos hQ,hQ,g,inv_inv _⟩ h₂ (cap4 P r) hd
    (H.cross.trans (le_mul_of_one_le_left (sq_nonneg _) (cap1 P r)))
    ((H.cw S).trans (H.short.trans (by gcongr))) S.crossing S.close S.margin

end Settings
end Layers

end RobustWave
