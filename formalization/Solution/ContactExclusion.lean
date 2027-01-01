module

public import Solution.SplitLower

/-! An exact local exclusion theorem for the paired test at a product minimum on two closed sets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}


def One (B : Body d X) (p : X) (U : Set (Site d)) (z : Site d) :=
  ∀ l H, Sums.Lower U z l H → l ≠ 0 → Outward B p z.2 l →
    ∃ v, Light B p z.2 l v ∧ 0 ≤ TestValue B p z.2 l H v

def All (B : Body d X) (p : X) (U : Set (Site d)) (z : Site d) :=
  ∀ l H, Sums.Lower U z l H → Outward B p z.2 l →
    ∀ v, Flex B p z.2 l v → 0 ≤ TestValue B p z.2 l H v

theorem Pass.contradiction (h : Pass B p j q G)
    (hj : j ∈ U ×ˢ V) (h₁ : One B p U j.1) (h₂ : All B p V j.2)
    {L : TwoForm (Joint d)} (hl : Sums.Lower (U ×ˢ V) j q L)
    (hs : Sums.Separate L) (he : ∀ u, L u u ≤ G u u) : False := by
  obtain ⟨ha,hb⟩ := split_lower hj hl
  obtain ⟨v,hv,hv'⟩ := h₁ _ _ ha h.live h.front
  obtain ⟨w,r,hw,hn⟩ := h.links v hv
  have hw' := h₂ _ _ hb h.back w hw
  have hh : PairValue B p j q L r v w < 0 :=
    (sub_le_sub (he (joined r v w)) le_rfl).trans_lt hn
  rw [split_value B p j q hs] at hh
  exact hh.not_ge (add_nonneg (mul_nonneg (sq_nonneg _) hv') hw')

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 600000 in
theorem small_error {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z]
    {x : Z} {f : Z → ℝ} (hf : ContinuousAt f x) (hz : f x = 0) (A R : E) :
    A + f x • R = A ∧ ContinuousAt (fun z ↦ A + f z • R) x :=
  ⟨by simp [hz], (continuousAt_const (y:=A)).add (hf.smul (continuousAt_const (y:=R)))⟩

variable [IsManifold (Iₑ d) ∞ X] {φ : Joint d → ℝ}

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
theorem contact_impossible (hB : Admissible B)
    (hs : IsClosed U) (ht : IsClosed V) (hj : j ∈ U ×ˢ V)
    (h₁ : ∀ᶠ z in 𝓝 j.1, z ∈ U → One B p U z)
    (h₂ : ∀ᶠ z in 𝓝 j.2, z ∈ V → All B p V z)
    (hf : ContDiffAt ℝ 2 φ j) (hm : IsLocalMinOn φ (U ×ˢ V) j)
    (h : Pass B p j (fderiv ℝ φ j) (fderiv ℝ (fderiv ℝ φ) j)) : False := by
  let A := fderiv ℝ (fderiv ℝ φ) j
  let L := fun a : Joint d × Jet d × ℝ ↦ A + a.2.2 • both d
  let a₀ := (j,fderiv ℝ φ j,(0:ℝ))
  obtain ⟨hz,hc⟩ := small_error (x:=a₀) (f:=fun a ↦ a.2.2) continuousAt_snd.snd rfl A (both d)
  have he : Pass B p a₀.1 a₀.2.1 (L a₀) := by unfold L; rw [hz]; exact h
  have hp := Pass.around (P:=fun a ↦ a.2.1) (J₀:=Prod.fst) (G₀:=L) hB he continuousAt_fst
    continuousAt_snd.fst hc
  have hh := hp.and ((continuousAt_fst.fst.eventually h₁).and (continuousAt_fst.snd.eventually h₂))
  obtain ⟨w,hw,q,R,ε,⟨ha,hb,hd⟩,hl,hsep,hbound⟩ :=
    Sums.sum_test_eventually hs ht hj hf hm both_bound (both_sep d) hh
  exact ha.contradiction hw (hb hw.1) (hd hw.2) hl hsep (fun u ↦ by
    change R u u ≤ (A + ε • both d) u u
    rw [add_apply,add_apply,smul_apply,smul_apply,smul_eq_mul]
    exact hbound u)

end Rays

end RobustWave
