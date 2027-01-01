module

public import Solution.TensorConnection

/-! The frozen recurrence yields a smooth multilinear tensor of every order. -/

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


theorem conn_reg (hB : Admissible B) (hz : z.2 ∈ (cₚ).target) (v w : E) :
    SmAt (fun y ↦ Γ B p y v w) z :=
  contDiffAt_const.prodMk ((hB.gamma_reg hz v.2 w.2).comp z contDiffAt_snd)

theorem Regular.corrected (h : Regular F z) (hB : Admissible B)
    (hz : z.2 ∈ (cₚ).target) (i : Fin n) (v : Fin (n+1) → E) :
    SmAt (fun y ↦ term B p y i (F y) v) z := by
  let u := fun y ↦ Γ B p y (v 0) (Fin.tail v i)
  have hu : SmAt u z := conn_reg hB hz _ _
  have hs : SmAt (fun y ↦ ∑ a, slot a (u y) *
      F y (update (Fin.tail v) i (basisST a))) z :=
    ContDiffAt.sum fun a _ ↦ ((slot a).contDiff.contDiffAt.comp z hu).mul (h.2 _)
  exact hs.congr_of_eventuallyEq (h.1.mono fun _ hi ↦ hi.expand_one _ _ _)

omit [IsManifold Iₑ ∞ X] in
theorem step (B : Body d X) (p : X) (f : ℝ × X → ℝ) (z : E) (v : Fin (n+1) → E) :
    cov B p f (n+1) z v =
      fderiv ℝ (fun y ↦ cov B p f n y (Fin.tail v)) z (v 0) -
        ∑ i, term B p z i (cov B p f n z) v := by
  rw [cov]; rfl

omit [IsManifold Iₑ ∞ X] in
theorem tensor_step (h : Regular (cov B p f n) z) : Multi (cov B p f (n+1) z) := by
  rw [show cov B p f (n+1) z = _ from funext (step B p f z)]
  exact h.differential.sub (Multi.sum (G:=fun i ↦ term B p z i (cov B p f n z))
    fun i ↦ h.multi.correction B p z i)

theorem regular (hB : Admissible B) (hz : z.2 ∈ (cₚ).target)
    (hf : ∀ᶠ y in 𝓝 z, SmAt (localField p f) y) (n : ℕ) : Regular (cov B p f n) z := by
  induction n generalizing z with
  | zero =>
    refine ⟨Eventually.of_forall fun y ↦ ?_,fun v ↦ ?_⟩
    · exact ⟨⟨cov B p f 0 y,fun _ i ↦ Fin.elim0 i,fun _ i ↦ Fin.elim0 i⟩,fun _ ↦ rfl⟩
    · simpa only [cov] using hf.self_of_nhds
  | succ n ih =>
    refine ⟨?_,fun v ↦ ?_⟩
    · filter_upwards [Rays.target_near (z:=z) hz,hf.eventually_nhds] with y hy hh
      exact tensor_step (ih hy hh)
    have hr := ih hz hf
    simp only [step]
    exact (((hr.2 _).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).sub
      (ContDiffAt.sum fun i _ ↦ hr.corrected hB hz i v)

end Covariant

end RobustWave
