module

public import Solution.FlowJet

/-! Sequences testing the finite order estimate. Only derivatives in the three physical directions occur in the normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → E} {x : E} {z : ℕ → E} {a b c k l : E → ℝ}
    {A B C D F G L M N T : ℝ}
local notation "Sm" => ContDiff ℝ ∞
namespace Frame
variable {J : Frame E} {h : E → ℝ}

def Radial (J : Frame E) (a : E → ℝ) := Sm a ∧ δ J.i a = 0 ∧ δ J.j a = 0

def w₀ (J : Frame E) (h : E → ℝ) := J.ε * δ J.t h
def w₁ (J : Frame E) (h : E → ℝ) := δ J.i h
def w₂ (J : Frame E) (h : E → ℝ) := δ J.j h

theorem sw₀ (J : Frame E) (ha : Sm a) : Sm (J.w₀ a) := J.se.mul (δ_reg ha _)
theorem sw₁ (J : Frame E) (ha : Sm a) : Sm (J.w₁ a) := δ_reg ha _
theorem sw₂ (J : Frame E) (ha : Sm a) : Sm (J.w₂ a) := δ_reg ha _

theorem X_linear (J : Frame E) (h a : E → ℝ) :
    X (J.vec h) a = J.ε * J.v₀ h * δ J.t a + J.v₁ h * δ J.i a + J.v₂ h * δ J.j a :=
  funext (J.X_vec h a)

theorem X_wave (J : Frame E) (h : E → ℝ) :
    X (J.vec h) h = J.w₀ h * J.v₀ h + J.w₁ h * J.v₁ h + J.w₂ h * J.v₂ h := by
  rw [J.X_linear]
  unfold w₀ w₁ w₂
  ring

theorem X_ε (J : Frame E) (h : E → ℝ) : X (J.vec h) J.ε = 0 := by
  rw [J.X_linear,J.et,J.ei,J.ej]
  ring

theorem X_radial (ha : J.Radial a) (h : E → ℝ) :
    X (J.vec h) a = J.ε * (J.v₀ h * δ J.t a) := by
  rw [J.X_linear,ha.2.1,ha.2.2]
  ring

structure Vanishing (J : Frame E) (h : E → ℝ) (x : E) (z : ℕ → E) : Prop where
  sh : ContDiff ℝ ∞ h
  rg : J.Radial J.g
  rm : J.Radial J.m
  rl : J.Radial J.l
  ez : J.ε x = 0
  pos : ∀ n, 0 < J.ε (z n)
  seq : Tendsto z atTop (𝓝 x)
  small : Scaled z (J.ε^2) h 0
  small₁ : Scaled z (J.ε^2) (X (J.vec h) h) 0
  small₂ : Scaled z (J.ε^2) (Y (J.vec h) h) 0
  small₃ : Scaled z (J.ε^2) (X (J.vec h) (Y (J.vec h) h)) 0

namespace Vanishing
variable (S : Vanishing J h x z)
include S

theorem sw : Sm (J.vec h) := J.svec S.sh
theorem εlim : Scaled z 1 J.ε 0 := (Scaled.plain S.seq J.se).change S.ez
theorem hx : h x = 0 := (Scaled.plain S.seq S.sh).unique
  (S.small.down S.εlim S.εlim S.pos)
theorem vzero : J.v₀ h x = 0 := by simp [v₀,S.ez,S.hx]

theorem jet (ha : Sm a) :
    FlowJet (J.vec h) z 1 a (a x) (X (J.vec h) a x) (Y (J.vec h) a x) :=
  .plain S.sw S.seq ha

theorem radial (ha : J.Radial a) : FlowJet (J.vec h) z 1 a (a x) 0 0 := by
  have h0 : Sm (J.v₀ h * δ J.t a) := (J.sv₀ S.sh).mul (δ_reg ha.1 _)
  apply (S.jet ha.1).norm rfl
  · simp [X_radial ha,S.ez]
  · rw [Y,X_radial ha h,X_prod _ J.se h0,J.X_ε]
    simp [S.ez]

theorem small_scaled (he : Scaled z k J.ε A) :
    FlowJet (J.vec h) z k h 0 0 0 :=
  ⟨S.sw,S.sh,S.small.down he S.εlim S.pos,S.small₁.down he S.εlim S.pos,
    S.small₂.down he S.εlim S.pos⟩

theorem grad_scaled (he : Scaled z k J.ε A) :
    FlowJet (J.vec h) z (k*k) (X (J.vec h) h) 0 0 0 := by
  have e : Scaled z (k*k) (J.ε^2) (A*A) := by rw [sq]; exact he.mul he
  have E n : 0 < (J.ε^2) (z n) := pow_pos (S.pos n) _
  exact ⟨S.sw,X_reg S.sw S.sh,(S.small₁.rescale e E).change (zero_mul _),
    (S.small₂.rescale e E).change (zero_mul _),(S.small₃.rescale e E).change (zero_mul _)⟩

theorem scale_ε : Scaled z J.ε J.ε 1 := by
  exact ((Scaled.const (z := z) 1).cancel S.pos).cong (by ext; simp)

theorem Xvanish (ha : J.Radial a) : Scaled z J.ε (X (J.vec h) a) 0 := by
  rw [X_radial ha]
  exact (((S.jet (J.sv₀ S.sh)).val.change S.vzero).right₀
    (S.jet (δ_reg ha.1 _)).val).cancel S.pos

end Vanishing

end Frame
end Layer

end RobustWave
