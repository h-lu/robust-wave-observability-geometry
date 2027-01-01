module

public import Solution.Cylinder

/-! Pullback of the torus function with the interpolated real exponential. Agreements on the two end intervals hold outside the layer as well. -/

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

def logAmp (w : ℝ) (p q : Tone) (x : Cyl) := exponent w p.k q.k (x.1/w)

def shell (L : Symbol) (a : Row) (w : ℝ) (p q : Tone) : Cyl → ℝ :=
  twist (logAmp w p q) ((family L).wave ∘ coords a w p q)

theorem logAmp_reg (w : ℝ) (p q : Tone) : Sm (logAmp w p q) :=
  (exponent_reg w p.k q.k).comp (by fun_prop : Sm (fun x : Cyl ↦ x.1/w))

theorem shell_repeats (hp : p.Integral P) (hq : q.Integral P) (L : Symbol)
    (a : Row) (w : ℝ) : Repeats P (shell L a w p q) := by
  intro i j x
  obtain ⟨m,hm⟩ := hp.shift i j
  obtain ⟨n,hn⟩ := hq.shift i j
  have he : coords a w p q (x + period P i j) =
      coords a w p q x + shift m n := by
    unfold coords
    rw [Tone.phase_add,Tone.phase_add,hm,hn]
    simp [period,shift,Prod.mk_add_mk]
  have hl : logAmp w p q (x+period P i j) = logAmp w p q x := by simp [logAmp,period]
  simp only [shell,twist,Function.comp_apply,he,hl,((family L).periods m n).2.1 _]

theorem shell_start (L : Symbol) (a : Row) (p q : Tone) (hw : 0 < w)
    (hx : x.1 < w/4) : shell L a w p q x = p.model 0 0 x := by
  have ht : x.1/w < 1/4 := (div_lt_iff₀ hw).mpr (by linarith)
  have he : (coords a w p q x).1 ∈ (family L).pure := Or.inr ⟨mem_univ _,ht⟩
  have h := (family L).pure_eq he
  change (family L).wave (coords a w p q x) =
    lead fall rise (coords a w p q x) at h
  simp only [shell,twist,Function.comp_apply,h,logAmp,exponent_start _ _ _ ht.le,
    mul_div_cancel₀ _ hw.ne']
  simp [lead,coords,lift,fall,rise,ramp_zero.mpr ht.le,mode,arg,Tone.model,neg_mul]

theorem shell_end (L : Symbol) (a : Row) (p q : Tone) (hw : 0 < w)
    (hx : 3*w/4 < x.1) :
    shell L a w p q x = q.model (decrease w p.k q.k) w x := by
  have ht : 3/4 < x.1/w := (lt_div_iff₀ hw).mpr (by linarith)
  have he : (coords a w p q x).1 ∈ (family L).pure := Or.inl ⟨mem_univ _,ht⟩
  have h := (family L).pure_eq he
  change (family L).wave (coords a w p q x) =
    lead fall rise (coords a w p q x) at h
  simp only [shell,twist,Function.comp_apply,h,logAmp,exponent_end _ _ _ ht.le,
    mul_div_cancel₀ _ hw.ne']
  simp [lead,coords,lift,fall,rise,ramp_one.mpr ht.le,mode,arg,Tone.model]

end Layers

end RobustWave
