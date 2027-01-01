module

public import Solution.TensorTransport

/-! The full change of coordinates for the iterated covariant derivatives in the statement. -/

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


theorem correct_change (hB : Admissible B) (h : z.2 ∈ (changeChart p q).source)
    (hs : Multi H) (he : ∀ w, A w = H (push p q z ∘ w))
    (v : Fin (n+1) → E) (i : Fin n) :
    term B p z i A v = H (update (push p q z ∘ Fin.tail v) i
      (fderiv ℝ (fun y ↦ push p q y (Fin.tail v i)) z (v 0))) +
      term B q (trans p q z) i H (push p q z ∘ v) := by
  unfold term
  rw [he,Function.comp_update,conn_transport hB h,hs.plus]
  rfl

theorem change (hB : Admissible B) (h : z.2 ∈ (changeChart p q).source)
    (hf : ∀ᶠ y in 𝓝 (trans p q z), SmAt (localField q f) y)
    (n : ℕ) (v : Fin n → E) :
    cov B p f n z v = cov B q f n (trans p q z) (push p q z ∘ v) := by
  induction n generalizing z with
  | zero =>
    rw [cov,cov]
    exact (localField_change h z.1 f).eq_of_nhds
  | succ n ih =>
    have hs : Regular (cov B q f n) (trans p q z) :=
      regular hB (changeChart_target h) hf n
    have he : (fun y ↦ cov B p f n y (Fin.tail v)) =ᶠ[𝓝 z]
        (fun y ↦ cov B q f n (trans p q y) (push p q y ∘ Fin.tail v)) := by
      filter_upwards [(trans_reg h).continuousAt.eventually hf.eventually_nhds,
        (continuousAt_snd (p:=z)).eventually ((changeChart p q).open_source.eventually_mem h)]
        with y hy hh
      exact ih hh hy _
    rw [step,step,he.fderiv_eq,hs.along h]
    simp only [correct_change hB h hs.multi (ih h hf) v,Finset.sum_add_distrib]
    rw [← sub_sub,add_sub_cancel_right]
    rfl

end Covariant

end RobustWave
