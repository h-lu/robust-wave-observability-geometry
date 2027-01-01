module

public import Solution.IntrinsicSize

/-! Rapid estimates for every covariant derivative in a fixed chart. -/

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
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W} {Z : Track d X W}
  {Y : Family ι X} {G : Family ι (Vec d)} {v₁ : ι → ℝ}


omit [IsManifold Iₑ ∞ X] [MeasurableSpace X] [ChartedSpace (Vec d) X] [TopologicalSpace X] in
theorem sum_jets {I : Type*} [Fintype I] {D : I → Family ι (Vec d)}
    (h : ∀ j, Jets T 0 true (D j)) :
    Jets T 0 true (fun i y ↦ ∑ j, D j i y) := by
  rw [show (fun i y ↦ ∑ j, D j i y) = ∑ j, D j by
    funext i y; simp only [Finset.sum_apply]]
  exact Jets.sum fun j _ ↦ h j

theorem coeff_jets (hB : Admissible B) (ht : T.limit.2 ∈ (cₚ).target)
    (a : Slot d) (u v : E) : Jets T 0 false (fun _ y ↦ slot a (Γ B p y u v)) := by
  apply Jets.fixed
  filter_upwards [Rays.target_near (z:=T.limit) ht] with z hz
  have hu := (slot a).contDiff.contDiffAt.comp z (conn_reg hB hz u v)
  simpa +instances only [←modelWithCornersSelf_prod,chartedSpaceSelf_prod,
    contMDiffAt_iff_contDiffAt] using! hu

omit [MeasurableSpace X] [IsManifold Iₑ ∞ X] in
theorem local_smooth (hf : Jets T 0 true (fun i ↦ localField p (Y i))) :
    ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (T.atPt i), SmAt (localField p (Y i)) y := by
  filter_upwards [hf.reg] with i hi
  exact hi.eventually_nhds.mono fun _ hh ↦ flat_local hh

theorem term_jets (hB : Admissible B) (ht : T.limit.2 ∈ (cₚ).target)
    (hf : Jets T 0 true (fun i ↦ localField p (Y i)))
    (hv : ∀ w, Jets T 0 true (fun i y ↦ cov B p (Y i) n y w))
    (j : Fin n) (v : Fin (n+1) → E) :
    Jets T 0 true (fun i y ↦ term B p y j (cov B p (Y i) n y) v) := by
  let u := v 0
  let w := Fin.tail v
  let D := fun (a : Slot d) (i : ι) (y : E) ↦ slot a (Γ B p y u (w j)) *
    cov B p (Y i) n y (update w j (basisST a))
  have hd (a) : Jets T 0 true (D a) :=
    (coeff_jets hB ht a u (w j)).mul (hv _)
  apply (sum_jets hd).congr
  filter_upwards [local_smooth hf,T.tend.eventually (Rays.target_near (z:=T.limit) ht)] with i hi hh
  have hs := (regular hB hh hi n).1
  exact hs.mono fun y hy ↦ (hy.expand_one w j (Γ B p y u (w j))).symm

theorem cov_jets (hB : Admissible B) (ht : T.limit.2 ∈ (cₚ).target)
    (hf : Jets T 0 true (fun i ↦ localField p (Y i))) (n : ℕ) (v : Fin n → E) :
    Jets T 0 true (fun i y ↦ cov B p (Y i) n y v) := by
  induction n with
  | zero => simpa only [cov] using hf
  | succ n ih =>
    simp only [step]
    exact ((ih (Fin.tail v)).next (v 0)).sub
      (sum_jets (D:=fun j i y ↦ term B p y j (cov B p (Y i) n y) v)
        (fun j ↦ term_jets hB ht hf ih j v))

end Covariant

end RobustWave
