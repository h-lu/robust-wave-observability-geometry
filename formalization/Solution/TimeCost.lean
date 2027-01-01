module

public import Solution.TimeJets

/-! First and second derivatives of the time cost in direction (l,1). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}

namespace Axes
variable {P : Axes}


def cost (P : Axes) (u : ℝ × ℝ) :=
  (1/2:ℝ)*(P.Q u.2*(u.1-P.f u.2)^2 - P.w u.2^2)

def rate (P : Axes) (s x : ℝ) :=
  q₁ (P.H s) (P.E s) (P.B s)*x^2/2 - P.Q s*x*P.c s - P.w s^2*P.L s

def curve (P : Axes) (s x l : ℝ) :=
  P.Q s*(l-P.c s)^2 + 2*q₁ (P.H s) (P.E s) (P.B s)*x*(l-P.c s) +
  q₂ P.K (P.H s) (P.E s) (P.B s) (P.g s) (P.G s)*x^2/2 -
    P.Q s*x*P.D s - P.w s^2*(P.K^2+P.L s^2)

theorem Valid.cost_smooth (h : P.Valid C s) (hp : P.Smooth) (t : ℝ) :
    ContDiffAt ℝ ∞ P.cost (t,s) :=
  contDiffAt_const.mul ((((h.smooth_Q hp).comp (t,s) (g:=P.Q) (f:=Prod.snd) contDiffAt_snd).mul
    ((contDiffAt_fst.sub (hp.f.contDiffAt.comp (t,s) contDiffAt_snd)).pow 2)).sub
      ((hp.w.contDiffAt.comp (t,s) contDiffAt_snd).pow 2))

theorem Valid.along (h : P.Valid C s) (hp : P.Smooth) (t l : ℝ) :
    Along P.cost (t,s) (l,1) (P.Q s*(t-P.f s)*l + P.rate s (t-P.f s))
      (P.curve s (t-P.f s) l) := by
  have ht : Along Prod.fst (t,s) (l,(1:ℝ)) l 0 :=
    Along.linear (ContinuousLinearMap.fst ℝ ℝ ℝ) _ _
  have hs : Along Prod.snd (t,s) (l,(1:ℝ)) 1 0 :=
    Along.linear (ContinuousLinearMap.snd ℝ ℝ ℝ) _ _
  have hh := ((((h.Q_jet hp hs).mul (ht.sub (hp.f_jet hs)).sq).sub
    (hp.w_jet hs).sq).const_mul (1/2))
  exact hh.eq (by dsimp only [rate]; ring) (by dsimp only [curve]; ring)

theorem Valid.df_out (h : P.Valid C s) (hp : P.Smooth) (t : ℝ) :
    fderiv ℝ P.cost (t,s) (0,1) = P.rate s (t-P.f s) := by
  rw [(h.along hp t 0).first,mul_zero,zero_add]

theorem Valid.df_in (h : P.Valid C s) (hp : P.Smooth) (t : ℝ) :
    fderiv ℝ P.cost (t,s) (1,0) = P.Q s*(t-P.f s) := by
  rw [show ((1:ℝ),(0:ℝ)) = ((1:ℝ),(1:ℝ))-(0,1) by simp,map_sub,
    (h.along hp t 1).first,h.df_out hp t]
  ring

theorem Valid.cost_curve (h : P.Valid C s) (hp : P.Smooth) (t l : ℝ) :
    fderiv ℝ (fderiv ℝ P.cost) (t,s) (l,1) (l,1) = P.curve s (t-P.f s) l := by
  rw [←c2_second (h.along hp t l).reg]
  exact (h.along hp t l).second

end Axes

end Profile

end RobustWave
