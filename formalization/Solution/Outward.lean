module

public import Solution.MainEnds

/-! From zero rate at the common central radius to the outer mode on either side. Both halves have identical initial angular and temporal frequencies. -/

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


structure Branch (R d P A B L M T : ℝ) (p : Tone) : Prop where
  full : ∃ w ∈ Icc L (2*L), ∃ q : Tone, Controlled q (M*T) ∧
    Run R d P A B w (L/4*T) p q (L/T)

structure Launch (R P A B L M T : ℝ) (p : Tone) : Prop where
  zero : p.k = 0
  center : Controlled p (M*T)
  both : ∀ d : ℝ, |d| = 1 → Branch R d P A B L M T p

theorem Run.shrink {u t : ℝ} (h : Run R d P A B w l p q u) (ht : t ≤ u) :
    Run R d P A B w l p q t := by
  obtain ⟨m,hm,g,hg,hu,he⟩ := h
  exact ⟨m,hm,g,hg,ht.trans hu,fun x hx ↦ he x (hx.trans_le (by gcongr))⟩

theorem terminal_size (hd : |d| = 1) (hR : 0 ≤ R) (hw : 0 ≤ w) (hw' : w ≤ 2*c) :
    |R+d*w| ≤ R+2*c := by
  apply (abs_add_le _ _).trans
  simpa [abs_of_nonneg hR,abs_mul,hd,abs_of_nonneg hw]

namespace Settings.Main
open Axes
variable {S : Settings P r η} {N : ℕ} {Q L₀ : ℝ} (H : S.Main Q L₀ N)
    (hR : r+2*L₀ ≤ R)
include H hR

theorem neg :
    Launch R P (-(Q^2)) (η*Q^2) L₀ (toneBound P (limit S.s) (R+2*L₀)) ((N:ℝ)^2)
      (S.mainTone R (-(Q^2)) 0 N 0) := by
  have hr := S.hr
  have hL := H.pos
  have hi := S.neg_init H.ready.pos
  have h0 : 0 ≤ R := by linarith
  refine ⟨by simp [mainTone,rounded,rate],H.main_bound hi (by rw [abs_of_nonneg h0]; linarith)
    (Nat.zero_le _),fun d hd ↦ ⟨?_⟩⟩
  exact ⟨L₀,⟨le_rfl,by linarith⟩,_,
    H.main_bound hi (terminal_size hd h0 hL.le (by linarith)) le_rfl,
    (H.run hi (by linarith) hd).shrink H.core_width⟩

theorem pos_launch :
    Launch R P (Q^2) (η*Q^2) L₀ (toneBound P (limit S.s) (R+2*L₀)) ((N:ℝ)^2)
      (S.preTone R Q 0) := by
  have hr := S.hr
  have hL := H.pos
  have hi := S.pos_init H.ready.pos
  have h0 : 0 ≤ R := by linarith
  refine ⟨S.start_rate _,H.pre_bound (by rw [abs_of_nonneg h0]; linarith),fun d hd ↦ ⟨?_⟩⟩
  have hw := H.ready.length
  have hw₀ : 0 < S.preLength Q :=
    add_pos (mul_pos S.n_pos (S.pw_pos H.ready.pos)) (S.cw_pos H.ready.pos)
  have h₁ := S.prepare H.ready (R := R) (by linarith) hd
  have h₂ := H.run hi (shift_lower hd (by linarith : r+L₀+L₀ ≤ R) hw₀.le hw) hd
  rw [H.match_cross] at h₂
  have h := h₁.append h₂
  rw [zero_add,add_assoc R,← mul_add] at h
  have h' : S.preLength Q + L₀ ≤ 2*L₀ := by linarith
  exact ⟨_,⟨by linarith,h'⟩,_,
    H.main_bound hi (terminal_size hd h0 (add_pos hw₀ hL).le h') le_rfl,h.shrink H.core_prep⟩

theorem launch {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ p, Launch R P (σ*Q^2) (η*Q^2) L₀
      (toneBound P (limit S.s) (R+2*L₀)) ((N:ℝ)^2) p := by
  rcases hσ with rfl|rfl
  · rw [one_mul]; exact ⟨_,H.pos_launch hR⟩
  · rw [neg_one_mul]; exact ⟨_,H.neg hR⟩

end Settings.Main

end Layers

end RobustWave
