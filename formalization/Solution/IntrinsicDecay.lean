module

public import Solution.CovariantDecay

/-! Rapid jet estimates imply an intrinsic norm bound on every converging track. -/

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


theorem inverse_cont (hB : Admissible B) (hz : z.2 ∈ (cₚ).target) (a b : Slot d) :
    ContinuousAt (fun y : E ↦ inverseST B p y.2 a b) z := by
  cases a <;> cases b
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  exact (hB.inverse_smooth hz _ _).continuousAt.comp continuousAt_snd

theorem product_rate (hB : Admissible B) (ht : T.limit.2 ∈ (cₚ).target) (a b : Tuple d n) :
    Poly R (fun i ↦ product B p (T.atPt i) a b) := by
  have hc : ContinuousAt (fun z ↦ product B p z a b) T.limit :=
    tendsto_finsetProd (f:=fun i (z : E) ↦ inverseST B p z.2 (a i) (b i)) Finset.univ
      (fun i _ ↦ (inverse_cont hB ht (a i) (b i)).tendsto)
  exact Poly.lim (hc.tendsto.comp T.tend)

theorem square_rate (hB : Admissible B) (ht : T.limit.2 ∈ (cₚ).target)
    (hf : Jets T 0 true (fun i ↦ localField p (Y i))) (n : ℕ) :
    Rapid R (fun i ↦ square B p (T.atPt i) (cov B p (Y i) n (T.atPt i))) := by
  let D := fun (a : Tuple d n) (i : ι) ↦ cov B p (Y i) n (T.atPt i) (basisST ∘ a)
  have hd (a) : Rapid R (D a) := (cov_jets hB ht hf n (basisST ∘ a)).value.rap
  apply total_rapid (g:=fun a i ↦ ∑ b, D a i * D b i * product B p (T.atPt i) a b)
  intro a _
  apply total_rapid (g:=fun b i ↦ D a i * D b i * product B p (T.atPt i) a b)
  intro b _
  exact ((hd a).mul (hd b).poly).mul (product_rate hB ht a b)

theorem bound (hB : Admissible B) (hx : Z.limit.2 ∈ (cₚ).source)
    (hf : Jets (Z.chart hx) 0 true (fun i ↦ localField p (Y i))) (n : ℕ) :
    ∀ᶠ i in R.l, jetSize B (Y i) n (Z.atPt i).1 (Z.atPt i).2 ≤ (R.ρ i)⁻¹ := by
  have ht : (Z.chart hx).limit.2 ∈ (cₚ).target := (cₚ).map_source hx
  have hr := square_rate hB ht hf n
  filter_upwards [hr (-2),R.pos,Z.tend.eventually (patch hx),local_smooth hf] with i hh hp hi ht'
  rw [size_at hB hi ht' n,Real.sqrt_le_iff]
  exact ⟨inv_nonneg.mpr hp.le,((le_abs_self _).trans hh).trans_eq (by
    rw [zpow_neg,zpow_ofNat,inv_pow])⟩

theorem tensor_bound (hB : Admissible B) (hf : Jets Z 0 true Y) (n : ℕ) :
    ∀ᶠ i in R.l, jetSize B (Y i) n (Z.atPt i).1 (Z.atPt i).2 ≤ (R.ρ i)⁻¹ := by
  have hx := mem_chart_source (Vec d) Z.limit.2
  exact bound hB hx (hf.chart hx) n

end Covariant

end RobustWave
