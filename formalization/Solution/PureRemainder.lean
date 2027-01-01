module

public import Solution.LeadShape

/-! Vanishing of the scaled angular third-order defect as the parameter approaches the closure of a pure region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞
namespace Family
variable (P : Family E) {z : Point E}

def third (w : Point E) (f : Field E) := δ w (δ w (δ w f)) + δ w f

theorem third_eq {w : Point E} (hw : w.1 = 0) (hf : Sm f)
    (hp : δ w P.h = δ w f + lift P.ε * δ w P.H.u)
    (hq : δ w (δ w P.h) = -f + lift P.ε * δ w (δ w P.H.u)) :
    third w P.h = lift P.ε * third w P.H.u := by
  have d := δ_reg (δ_reg P.H.wave.reg w) w
  have t : Sm (lift P.ε * δ w (δ w P.H.u)) := (lift_reg P.se).mul d
  unfold third
  rw [hq,hp,δ_add (a := -f) hf.neg t,δ_neg,δ_lift_mul P.se d hw]
  ring

theorem third_zero (hz : z.1 ∈ closure P.pure) (w : Point E) :
    third w P.H.u z = 0 := by
  have H : EqOn P.H.u 0 (Prod.fst ⁻¹' P.pure) := fun _ hy ↦ P.H.wave.zero_on hy
  have ho : IsOpen (Prod.fst ⁻¹' P.pure : Set (Point E)) :=
    P.ends.isOpen.preimage continuous_fst
  have h₁ := δ_eqOn_zero H ho w
  have h₃ := δ_eqOn_zero (δ_eqOn_zero h₁ ho w) ho w
  have h : EqOn (fun x ↦ third w P.H.u (x,z.2)) 0 P.pure := by
    intro x hx
    have hx' : (x,z.2) ∈ Prod.fst ⁻¹' P.pure := hx
    simp only [third,Pi.add_apply,h₁ hx',h₃ hx',Pi.zero_apply,add_zero]
  have hc : Sm (third w P.H.u) := (δ_reg (δ_reg (δ_reg P.H.wave.reg _) _) _).add
    (δ_reg P.H.wave.reg _)
  exact h.closure (hc.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const hz

theorem third_scaled {Z : ℕ → Point E} (S : P.J.Vanishing P.h z Z)
    (hz : z.1 ∈ closure P.pure) (w : Point E) :
    Scaled Z (lift P.ε) (lift P.ε * third w P.H.u) 0 := by
  have hc : Sm (third w P.H.u) := (δ_reg (δ_reg (δ_reg P.H.wave.reg _) _) _).add
    (δ_reg P.H.wave.reg _)
  exact ((Scaled.plain S.seq hc).change (P.third_zero hz w)).cancel S.pos

theorem endpoints {Z : ℕ → Point E} (S : P.J.Vanishing P.h z Z)
    (hz : z.1 ∈ closure P.pure) :
    Scaled Z (lift P.ε) (third angX P.h) 0 ∧ Scaled Z (lift P.ε) (third angY P.h) 0 :=
  ⟨(P.third_scaled S hz _).cong (P.third_eq (w := angX) rfl P.sa₁ P.dx P.dxx),
   (P.third_scaled S hz _).cong (P.third_eq (w := angY) rfl P.sa₂ P.dy P.dyy)⟩

end Family

end Layer

end RobustWave
