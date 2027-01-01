module

public import Solution.OuterScale

/-! Uniform availability of the coefficients and determinant on the entire positive-height region. The choices remain independent of the evaluation point. -/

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

theorem ultra_all {X : Type*} {p : ι → X → Prop}
    (h : ∀ x : ι → X, ∀ᶠ i in v, p i (x i)) :
    ∀ᶠ i in v, ∀ x, p i x := by
  rcases v.em (fun i ↦ ∀ x, p i x) with he|he
  · exact he
  have hh : ∀ᶠ i in v, ∃ x, ¬p i x := he.mono fun _ hi ↦ not_forall.mp hi
  obtain ⟨_,x,_⟩ := hh.exists
  classical
  let u := fun i ↦ if hi : ∃ x, ¬p i x then hi.choose else x
  obtain ⟨i,hi,hp⟩ := (hh.and (h u)).exists
  rw [show u i = hi.choose by simp [u,hi]] at hp
  exact (hi.choose_spec hp).elim

def number (P : Region d) (z : Flat d) := ⌊P.m z-1⌋₊
def rankAt (P : Region d) (z : Flat d) := (number P z:ℝ)+1
theorem rank_one (P : Region d) (z : Flat d) : 1 ≤ rankAt P z := by simp [rankAt]
theorem rank_band {z : Flat d} (h : P.Active z) : P.band (rankAt P z) z := band_at h

namespace Run
variable (h : Run v Q) (hΩ : SmoothDomain Ω)
include h hΩ

theorem ready : ∀ᶠ i in v, (Q i).Ready Ω := by
  apply ultra_all
  intro j
  have hj : ∀ᶠ i in v, 1 ≤ (j i:ℝ)+1 := Eventually.of_forall fun _ ↦ by simp
  exact ((h.sweep hj).cost hΩ).1

omit hΩ in
theorem points (x : ι → Flat d) :
    ∃ R : Scale ι, R.l = v ∧ Sweep R Q (fun i ↦ rankAt P (x i)) :=
  ⟨_,rfl,h.sweep (Eventually.of_forall fun i ↦ rank_one P (x i))⟩

theorem repaired (hu : ∀ᶠ i in v, (Q i).Chosen Ω (u i)) :
    ∀ᶠ i in v, (Q i).Repaired Ω (u i) := by
  suffices hh : ∀ᶠ i in v, ∀ z, P.Active z → (Q i).detAt Ω (u i) z ≠ 0 from
    (hu.and hh).mono fun _ hi ↦ ⟨hi.1,hi.2⟩
  apply ultra_all
  intro x
  rcases v.em (fun i ↦ P.Active (x i)) with he|he
  · let hj := Eventually.of_forall (f:=(v:Filter ι)) fun i ↦ rank_one P (x i)
    have hs := h.sweep hj
    have hb := he.mono fun i hi ↦ rank_band hi
    obtain ⟨W,T,hx,_,hw⟩ := hs.track (x:=x) (hb.mono fun _ hi ↦ band_in hi)
    have hb' : ∀ᶠ i in v, P.band (rankAt P (x i)) (T.atPt i) := by rwa [hx]
    have hd := hs.det (j:=fun i ↦ number P (x i)) hΩ hb' hu hw
    rw [hx] at hd
    exact hd.mono fun _ hi _ ↦ hi
  · exact he.mono fun _ hi hh ↦ (hi hh).elim
end Run

theorem outer_repair (P : Region d) (hΩ : SmoothDomain Ω) :
    ∀ᶠ Q in outer P, ∃ u, Q.Repaired Ω u := by
  apply all_ultra
  intro v hv
  have h : Run v (id : Batch P → Batch P) := tendsto_id.mono_left hv
  have hh := (h.ready hΩ).mono fun _ hi ↦ hi.choose
  have ht : Thin (h.stage (J:=fun _ ↦ 1) (Eventually.of_forall fun _ ↦ le_rfl)) := ⟨v,rfl⟩
  obtain ⟨u,hu⟩ := ht.pick hh
  exact (h.repaired hΩ hu).mono fun i hi ↦ ⟨u i,hi⟩

end Packet

end RobustWave
