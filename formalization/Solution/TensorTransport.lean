module

public import Solution.CovariantRegular

/-! A change of chart differentiates each slot once, in addition to the derivative of the tensor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Covariant

open Lorentz.Repair Rays.Waves Packet
open Function (update)
open ContinuousMultilinearMap
variable {d n k : ℕ}
local notation "E" => ℝ × Vec d
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "slot" => Lorentz.Repair.entry
local notation "ML" n:max => MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ E) ℝ
local notation "CT" n:max => ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ
variable {s t : ℝ} {v w : Fin n → ℝ × Vec d} {z u : ℝ × Vec d}
  {A H : (Fin n → ℝ × Vec d) → ℝ} {F : ℝ × Vec d → (Fin n → ℝ × Vec d) → ℝ}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X] [MeasurableSpace X]
  {B : Body d X} {p q : X} {f : ℝ × X → ℝ} {x y : Vec d}
local notation "Iₑ" => 𝓘(ℝ, Vec d)
local notation "cₚ" => chartAt (Vec d) p
local notation "cₛ" => chartAt (Vec d) q
variable [IsManifold 𝓘(ℝ, Vec d) ∞ X]


def trans (p q : X) := productMap 0 (changeChart (d:=d) p q)
def push (p q : X) (z : ℝ × Vec d) := fderiv ℝ (trans (d:=d) p q) z

omit [MeasurableSpace X] in
theorem trans_reg (h : z.2 ∈ (changeChart p q).source) : SmAt (trans p q) z :=
  (contDiffAt_fst.sub contDiffAt_const).prodMk ((changeChart_smooth h).comp z contDiffAt_snd)

omit [MeasurableSpace X] in
theorem push_eval (h : z.2 ∈ (changeChart p q).source) (v : E) :
    push p q z v = (v.1,fderiv ℝ (changeChart p q) z.2 v.2) :=
  productMap_deriv ((changeChart_smooth h).differentiableAt (by simp)) 0 v

theorem conn_transport (hB : Admissible B) (h : z.2 ∈ (changeChart p q).source) (u v : E) :
    push p q z (Γ B p z u v) = fderiv ℝ (fun y ↦ push p q y v) z u +
      Γ B q (trans p q z) (push p q z u) (push p q z v) := by
  have ht : ContDiffAt ℝ 2 (changeChart p q) z.2 := (changeChart_smooth h).of_le (by simp)
  rw [push_eval h,push_eval h,push_eval h]
  have he := productMap_second (z:=z) ht 0 u v
  change fderiv ℝ (fun y ↦ push p q y v) z u = _ at he
  rw [he]
  exact Prod.ext (zero_add _).symm (hB.gamma_change h u.2 v.2)

omit [IsManifold Iₑ ∞ X] [MeasurableSpace X] in
theorem Regular.pull {g : E → E} (h : Regular F (g z)) (hg : SmAt g z) :
    Regular (F ∘ g) z :=
  ⟨hg.continuousAt.eventually h.1,fun v ↦ (h.2 v).comp z hg⟩

omit [MeasurableSpace X] in
theorem Regular.along (h : z.2 ∈ (changeChart p q).source) (hs : Regular F (trans p q z))
    (u : E) (w : Fin n → E) :
    fderiv ℝ (fun y ↦ F (trans p q y) (push p q y ∘ w)) z u =
      fderiv ℝ (fun y ↦ F y (push p q z ∘ w)) (trans p q z) (push p q z u) +
        ∑ i, F (trans p q z) (update (push p q z ∘ w) i
          (fderiv ℝ (fun y ↦ push p q y (w i)) z u)) := by
  have hg := trans_reg h
  let V := fun (i : Fin n) (y : E) ↦ push p q y (w i)
  have hv (i : Fin n) : DifferentiableAt ℝ (V i) z :=
    (((hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp))
  have he := (hs.pull hg).variable_slots hv u
  apply he.trans
  refine congrArg (· + _) ?_
  have hj := fderiv_comp z ((hs.2 (push p q z ∘ w)).differentiableAt (by simp))
    (hg.differentiableAt (by simp))
  exact DFunLike.congr_fun hj u

end Covariant

end RobustWave
