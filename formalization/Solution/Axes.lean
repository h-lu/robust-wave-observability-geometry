module

public import Solution.LongBase

/-! Smooth center and unequal axes of a time comparison. First and second derivatives are ordinary real derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real


structure Axes where
  K : ℝ
  w : ℝ → ℝ
  L : ℝ → ℝ
  H : ℝ → ℝ
  g : ℝ → ℝ
  G : ℝ → ℝ
  f : ℝ → ℝ
  c : ℝ → ℝ
  D : ℝ → ℝ

namespace Axes
variable (P : Axes)

def E (s : ℝ) := (P.w s/P.H s)^2
def B (s : ℝ) := P.H s*P.L s-P.g s
def Q (s : ℝ) := P.E s/(1-P.E s)

structure Smooth : Prop where
  w : ContDiff ℝ ∞ P.w
  H : ContDiff ℝ ∞ P.H
  f : ContDiff ℝ ∞ P.f
  w₁ : ∀ s, HasDerivAt P.w (P.w s*P.L s) s
  w₂ : ∀ s, HasDerivAt (fun t ↦ P.w t*P.L t) (P.w s*P.K^2) s
  H₁ : ∀ s, HasDerivAt P.H (P.g s) s
  H₂ : ∀ s, HasDerivAt P.g (P.G s) s
  f₁ : ∀ s, HasDerivAt P.f (P.c s) s
  f₂ : ∀ s, HasDerivAt P.c (P.D s) s

def strong (C s : ℝ) := ∀ a ∈ J 1, Wins C P.K (P.H s) (P.E s) a (P.B s)
    (P.c s) (P.g s) (P.D s) (P.G s)

structure Valid (C s : ℝ) : Prop where
  positive : 0 < P.w s
  narrow : P.w s < P.H s
  tests : P.strong C s

def near (b K r A e : ℝ) : Axes where
  K := K
  w := fun s ↦ r*cosh (K*s)
  L := fun s ↦ K*sinh (K*s)/cosh (K*s)
  H := fun s ↦ r*cosh (K*b) + e*((cosh (A*s)-cosh (A*b)+sinh (A*b)/4)/A)
  g := fun s ↦ 0+e*sinh (A*s)
  G := fun s ↦ e*A*cosh (A*s)
  f := fun s ↦ s + e*(-sinh (A*s)/A)
  c := fun s ↦ 1+e*(-cosh (A*s))
  D := fun s ↦ e*A*(-sinh (A*s))

def far (b K r A e : ℝ) : Axes where
  K := K
  w := fun s ↦ r*exp (K*s)
  L := fun _ ↦ K
  H := fun s ↦ s+2*b + e*(exp (-A*s)/A)
  g := fun s ↦ 1+e*(-exp (-A*s))
  G := fun s ↦ e*A*exp (-A*s)
  f := fun _ ↦ 0
  c := fun _ ↦ 0
  D := fun _ ↦ 0
end Axes

end Profile

end RobustWave
