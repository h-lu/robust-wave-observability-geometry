module

public import Solution.Amplitude

/-! The real cylinder uses directed radial distance, polar angle and time. Integral phase data produce simultaneous angular and prescribed time periods. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

abbrev Cyl := ℝ × ℝ × ℝ
def er : Cyl := (1,0,0)
def ea : Cyl := (0,1,0)
def et : Cyl := (0,0,1)

structure Tone where
  k : ℝ
  m : ℝ
  τ : ℝ


open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}

def op (r : ℝ) (u : Cyl → ℝ) (x : Cyl) :=
  δ₂ er er u x + δ₂ ea ea u x / r^2 - δ₂ et et u x

def period (P : ℝ) (i j : ℤ) : Cyl := (0,i*(2*π),j*P)
def Repeats (P : ℝ) (u : Cyl → ℝ) := ∀ i j, Function.Periodic u (period P i j)

namespace Tone

def phase (p : Tone) (x : Cyl) := p.m*x.2.1 + p.τ*x.2.2
def model (p : Tone) (d b : ℝ) (x : Cyl) :=
  Real.exp (-d-p.k*(x.1-b)) * Real.cos (p.phase x)

def Integral (p : Tone) (P : ℝ) :=
  (∃ i : ℤ, p.m = i) ∧ (∃ j : ℤ, p.τ*P = j*(2*π))

theorem phase_add (p : Tone) (x y : Cyl) : p.phase (x+y) = p.phase x + p.phase y := by
  simp only [phase,Prod.snd_add,Prod.fst_add]
  ring

theorem Integral.shift (h : p.Integral P) (i j : ℤ) :
    ∃ k : ℤ, p.phase (period P i j) = k*(2*π) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  refine ⟨a*i+b*j,?_⟩
  simp only [phase,period,ha,Int.cast_add,Int.cast_mul]
  linear_combination (j:ℝ)*hb

theorem model_smooth (p : Tone) (d b : ℝ) : Sm (p.model d b) := by
  unfold model phase
  fun_prop

theorem model_repeats (hp : p.Integral P) (d b : ℝ) : Repeats P (p.model d b) := by
  intro i j x
  obtain ⟨n,h⟩ := hp.shift i j
  rw [model,model,phase_add,h,Real.cos_add_int_mul_two_pi]
  simp [period]

def phaseL (p : Tone) : Cyl →L[ℝ] ℝ :=
  (p.m • ContinuousLinearMap.fst ℝ ℝ ℝ + p.τ • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem dphase (p : Tone) (x v : Cyl) : fderiv ℝ p.phase x v = p.phase v :=
  DFunLike.congr_fun (p.phaseL.hasFDerivAt (x := x)).fderiv v

end Tone

def coords (a : Row) (w : ℝ) (p q : Tone) (x : Cyl) : Point Base :=
  ((a,x.1/w),p.phase x,q.phase x)

theorem coords_reg (a : Row) (w : ℝ) (p q : Tone) : Sm (coords a w p q) := by
  unfold coords Tone.phase
  fun_prop

theorem carries (a : Row) (w : ℝ) (p q : Tone) (v : Cyl) :
    Carries (coords a w p q) v ((0,v.1/w),p.phase v,q.phase v) := by
  refine ⟨coords_reg _ _ _ _,fun y ↦ ?_⟩
  have h1 : HasFDerivAt (fun x : Cyl ↦ x.1/w) (w⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) y := by
    rw [show (fun x : Cyl ↦ x.1/w) = w⁻¹ • (Prod.fst : Cyl → ℝ) by ext; simp [div_eq_mul_inv,mul_comm]]
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).const_smul w⁻¹
  have h := ((hasFDerivAt_const (𝕜 := ℝ) a y).prodMk h1).prodMk
    ((p.phaseL.hasFDerivAt (x := y)).prodMk q.phaseL.hasFDerivAt)
  have hh : coords a w p q = (fun z : Cyl ↦ ((a,z.1/w),p.phaseL z,q.phaseL z)) := rfl
  rw [hh,h.fderiv]
  simp [Tone.phaseL,Tone.phase,div_eq_mul_inv,mul_comm]

theorem radial_pull (a : Row) (w : ℝ) (p q : Tone) :
    Carries (coords a w p q) er (w⁻¹ • slow dir) := by
  convert carries a w p q er using 1
  simp [er,slow,dir,Tone.phase,Prod.smul_mk]

theorem angular_pull (a : Row) (w : ℝ) (p q : Tone) :
    Carries (coords a w p q) ea (p.m • angX + q.m • angY) := by
  convert carries a w p q ea using 1
  simp [ea,angX,angY,Tone.phase,Prod.smul_mk,Prod.mk_add_mk]
  rfl

theorem temporal_pull (a : Row) (w : ℝ) (p q : Tone) :
    Carries (coords a w p q) et (p.τ • angX + q.τ • angY) := by
  convert carries a w p q et using 1
  simp [et,angX,angY,Tone.phase,Prod.smul_mk,Prod.mk_add_mk]
  rfl

end Layers

end RobustWave
