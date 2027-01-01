module

public import Solution.Resonance

/-! Synthesis of every odd Fourier mode. The polynomial Bézout identity (A−B)²+4AB=1 makes the construction uniform at the equal amplitudes and at pure ends. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

namespace Synth

theorem fundamental (h : A+B=1) : Synth A B (mode 1 0) := by
  have h0 : Synth A B (lead A B) := by
    simpa only [mode_zero,mul_one] using prod (A := A) (B := B) 0 0 (by norm_num)
  have hd := h0.left.sub (exchange A B).right
  have ht := neighbors A B (p := 2) le_rfl (by norm_num)
  norm_num at ht
  have he := ht.right.sub (pure_other A B (p := 3) le_rfl (by rw [Int.odd_iff]; decide)).left
  have hm := (hd.left.sub hd.right).add he.twice.twice
  have ha : lift A + lift B = 1 := congrArg lift h
  have hb : lift B = 1 - lift A := eq_sub_of_add_eq' ha
  convert! hm using 1
  rw [lead,hb]
  ring

theorem higher (h : A+B=1) {p : ℤ} (hp : 1 ≤ p) (he : Odd p)
    (hi : Synth A B (mode p 0)) : Synth A B (mode (p+2) 0) := by
  rw [Int.odd_iff] at he
  have hn := neighbors A B (p := p+1) (by omega) (by rw [Int.even_iff]; omega)
  rw [add_sub_cancel_right,show p+1+1 = p+2 by ring,mul_add] at hn
  have hl := hn.sub hi.left
  rw [add_sub_cancel_left] at hl
  have hr := pure_other A B (p := p+2) (by omega) (by rw [Int.odd_iff]; omega)
  have ha : lift A + lift B = 1 := congrArg lift h
  have hm := hl.add hr
  rwa [← add_mul,ha,one_mul] at hm

theorem positive (h : A+B=1) {p : ℤ} (hp : 1 ≤ p) (he : Odd p) :
    Synth A B (mode p 0) := by
  have hu (n : ℕ) : Synth A B (mode (2*n+1) 0) := by
    induction n with
    | zero => simpa using fundamental h
    | succ n ih =>
      rw [show 2*((n+1:ℕ):ℤ)+1 = (2*(n:ℤ)+1)+2 by omega]
      exact higher h (by omega) (by rw [Int.odd_iff]; omega) ih
  rw [Int.odd_iff] at he
  simpa only [show 2*((p/2).toNat:ℤ)+1 = p by omega] using hu (p/2).toNat

theorem pure (h : A+B=1) {p : ℤ} (he : Odd p) : Synth A B (mode p 0) := by
  by_cases hp : 1 ≤ p
  · exact positive h hp he
  rw [Int.odd_iff] at he
  rw [← mode_neg,neg_zero]
  exact positive h (by omega) (by rw [Int.odd_iff]; omega)

theorem odd (h : A+B=1) (p q : ℤ) (he : Odd (p+q)) : Synth A B (mode p q) := by
  by_cases hq : q = 0
  · subst q
    exact pure h (by simpa using he)
  by_cases hp : p = 0
  · subst p
    simpa only [swap_mode] using (pure (A := B) (B := A) (p := q)
      (by rwa [add_comm]) (by simpa using he)).flip
  exact mixed p q hp hq he

end Synth

end Layer

end RobustWave
