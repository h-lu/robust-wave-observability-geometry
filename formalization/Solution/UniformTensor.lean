module

public import Solution.TensorRates

/-! The potential change is exponentially small on the entire closed slab. The estimate includes the interface and is uniform over every selected array satisfying the correction conditions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {P : StarFront.Region d} {Ω : Set (Vec d)}
    {Q : ι → Batch P} {J : ι → ℝ} {j : ι → ℕ} {u : ι → Coeff P} {x : ι → Flat d}
    {l : Filter ι} {v : Ultrafilter ι}

open StarFront
namespace Run
variable (h : Run v Q) (hΩ : SmoothDomain Ω)
    (hu : ∀ᶠ i in v, (Q i).Repaired Ω (u i))
include h hΩ hu
theorem active_bound (hx : ∀ᶠ i in v, P.Active (x i)) (r : ℕ) :
    ∀ᶠ i in v, jetSize (flat Ω) ((Q i).deltaV Ω (u i)) r (x i).1 (x i).2 ≤ (Q i).μ⁻¹ := by
  let hj := Eventually.of_forall (f:=(v:Filter ι)) fun i ↦ rank_one P (x i)
  have hs := h.sweep hj
  have hb := hx.mono fun _ hi ↦ rank_band hi
  obtain ⟨W,T,hx',_,hw⟩ := hs.track (x:=x) (hb.mono fun _ hi ↦ band_in hi)
  have hb' : ∀ᶠ i in v, P.band (rankAt P (x i)) (T.atPt i) := by rwa [hx']
  have hd := hs.potential (j:=fun i ↦ number P (x i)) hΩ hb' (hu.mono fun _ hi ↦ hi.chosen) hw
  have he : Jets T 0 true (fun i ↦ (Q i).deltaV Ω (u i)) := by
    apply hd.congr
    exact hb'.mono fun _ hi ↦ (zero_inside P.cont hi.1.2 _).symm
  have ht := tensor_bound Ω he r
  rw [hx'] at ht
  filter_upwards [ht] with i hi
  exact hi.trans (inv_anti₀ (Q i).μpos ((Q i).μ_le (rank_one P (x i))))

theorem strip_bound (x : ι → Flat d) (r : ℕ) :
    ∀ᶠ i in v, x i ∈ strip P →
      jetSize (flat Ω) ((Q i).deltaV Ω (u i)) r (x i).1 (x i).2 ≤ (Q i).μ⁻¹ := by
  rcases v.em (fun i ↦ P.Active (x i)) with ha|ha
  · exact (h.active_bound hΩ hu ha r).mono fun _ hi _ ↦ hi
  · filter_upwards [ha,hu] with i hi hh he
    have h₀ : P.h (x i) ≤ 0 := le_of_not_gt fun hp ↦ hi ⟨le_of_lt he,hp⟩
    exact (tensor_zero P (hh.glue_shift hΩ) Ω he h₀ r).le.trans (inv_pos.mpr (Q i).μpos).le

theorem bounded (k : ℕ) :
    ∀ᶠ i in v, CkBound (flat Ω) (P.b+P.a/2) ((Q i).deltaV Ω (u i)) k (Q i).μ⁻¹ := by
  have hh (r : ℕ) : ∀ᶠ i in v, ∀ x ∈ strip P,
      jetSize (flat Ω) ((Q i).deltaV Ω (u i)) r x.1 x.2 ≤ (Q i).μ⁻¹ :=
    ultra_all (fun x ↦ h.strip_bound hΩ hu x r)
  filter_upwards [(eventually_all_finset (Finset.range (k+1))).mpr
    (fun r _ ↦ hh r)] with i hi
  intro r hr t ht p _
  exact hi _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) (t,p) (in_strip P _ ht)
end Run

theorem outer_bound (P : Region d) (hΩ : SmoothDomain Ω) (k : ℕ) :
    ∀ᶠ Q in outer P, ∀ u, Q.Repaired Ω u →
      CkBound (flat Ω) (P.b+P.a/2) (Q.deltaV Ω u) k Q.μ⁻¹ := by
  apply all_ultra
  intro v hv
  have h : Run v (id : Batch P → Batch P) := tendsto_id.mono_left hv
  apply ultra_all
  intro u
  rcases v.em (fun i ↦ i.Repaired Ω (u i)) with hu|hu
  · exact (h.bounded hΩ hu k).mono fun _ hi _ ↦ hi
  · exact hu.mono fun _ hi he ↦ (hi he).elim

end Packet

end RobustWave
