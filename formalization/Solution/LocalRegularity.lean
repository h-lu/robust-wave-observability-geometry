module

public import Solution.PushBound
public import Solution.CutPair
public import Solution.EllipticExtension
public import Solution.HalfRegularity

/-! For the Dirichlet resolvent on the original body, all localized approximating sequences converge in the first order space of the half-space to a second order function. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

variable [SecondCountableTopology X]

set_option maxHeartbeats 820000 in
theorem Piece.regular_limit (F : Lp (Vec n) 2 B.vol)
    {U : ℕ → Core hB n}
    (hU : Tendsto (fun j ↦ Core.embed hB n (U j)) atTop (𝓝 ((H₀.value hB n).adjoint F)))
    (C : Piece B) (i : Fin n) :
    ∃ (w : W1p0 volume (upper m) 2) (W : Wkp volume (upper m) 2 2),
      Tendsto (fun j ↦ C.full i (U j)) atTop (𝓝 w) ∧ Wkp.lowerOrder 1 W = w.val := by
  obtain ⟨R⟩ := C.plateau
  obtain ⟨a,l,L,K,ha,hK,he,_⟩ := elliptic_extend (d := m+1) (a := C.P.coeff)
    C.compact C.P.e.open_source C.loc
    (fun i j y hy ↦ (C.P.coeff_reg hB hy i j).contDiffWithinAt)
    (fun _ hy _ hξ ↦ C.P.coeff_pos hy hξ)
  obtain ⟨w,hw⟩ := C.full_limit i hU
  obtain ⟨D,hD,hcut⟩ := Core.cut_limit_bound hB F hU C.reg
  obtain ⟨D',_,hpush⟩ := R.push_test_bound hB
  have hEq : EqOn a C.P.coeff C.K := fun _ hy ↦ (he _ hy).eq_of_nhds
  suffices h : ∃ W : Wkp volume (upper m) 2 2, Wkp.lowerOrder 1 W = w.val from
    h.elim fun W hW ↦ ⟨w,W,hw,hW⟩
  apply half_regular_of_bound (axis_ne_zero (0 : Fin (m+1))) mem_upper ha hK w (D * D')
  intro φ
  have ht := (form_seq hw ha hK φ).congr (fun j ↦ R.form_eq hB hEq i (U j) φ)
  rw [mul_assoc]
  exact (hcut i _ (R.smooth φ.contDiff) (fun _ hx ↦ R.push_test_zero hB φ hx) _ ht).trans
    (mul_le_mul_of_nonneg_left (hpush φ) hD)

end RobustWave
