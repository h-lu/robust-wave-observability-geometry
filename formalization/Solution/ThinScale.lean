module

public import Solution.ColumnGerm

/-! Ultrafilter tests allow exact case splits, compact limits, and the alternative between a polynomial reciprocal and rapid decay. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}

variable {f g : ι → ℝ} {e : ℤ} {c : Bool}

theorem grade_mono (hf : Grade W e c f) (hg : ∀ᶠ i in R.l, |g i| ≤ |f i|) :
    Grade W e c g := by
  have h : ∀ᶠ i in R.l, |normalized W e g i| ≤ |normalized W e f i| := by
    filter_upwards [hg] with i hi
    simp only [normalized,Pi.div_apply,abs_div]
    exact div_le_div_of_nonneg_right hi (abs_nonneg _)
  exact ⟨hf.poly.mono h,fun hc ↦ (hf.fast hc).mono h⟩

theorem grade_factor {a : ι → ℝ} (hf : Grade W e c f) (ha : Poly R a)
    (hg : ∀ᶠ i in R.l, |g i| ≤ a i * f i) : Grade W e c g := by
  apply grade_mono (f:=a*f)
  · simpa using (Grade.plain ha W).mul hf
  · exact hg.mono fun _ h ↦ h.trans (le_abs_self _)

def Thin (R : Scale ι) := ∃ u : Ultrafilter ι, ↑u = R.l

namespace Thin
variable (h : Thin R)
include h
theorem live : R.l.NeBot := by
  obtain ⟨u,he⟩ := h
  rw [←he]
  infer_instance

theorem split (p : ι → Prop) : (∀ᶠ i in R.l, p i) ∨ (∀ᶠ i in R.l, ¬p i) := by
  obtain ⟨u,he⟩ := h
  rw [←he]
  exact u.em p

theorem or {p q : ι → Prop} (hp : ∀ᶠ i in R.l, p i ∨ q i) :
    (∀ᶠ i in R.l, p i) ∨ (∀ᶠ i in R.l, q i) := by
  obtain ⟨u,he⟩ := h
  rw [←he] at hp ⊢
  exact Ultrafilter.eventually_or.mp hp

theorem compact {E : Type*} [TopologicalSpace E] {a : ι → E} {s : Set E}
    (hs : IsCompact s) (ha : ∀ᶠ i in R.l, a i ∈ s) :
    ∃ x ∈ s, Tendsto a R.l (𝓝 x) := by
  obtain ⟨u,he⟩ := h
  rw [←he] at ha ⊢
  simp only [Tendsto,←Ultrafilter.coe_map]
  apply isCompact_iff_ultrafilter_le_nhds.mp hs
  rw [Ultrafilter.coe_map,le_principal_iff]
  exact ha

theorem inverse (hf : ∀ᶠ i in R.l, f i ≠ 0) (hn : ¬ Poly R f⁻¹) : Rapid R f := by
  intro j
  rcases h.split (fun i ↦ |f i| ≤ R.ρ i ^ j) with ha|ha
  · exact ha
  exfalso
  apply hn
  refine ⟨-j,?_⟩
  filter_upwards [ha,hf,R.pos] with i hi hu hp
  rw [Pi.inv_apply,abs_inv,zpow_neg]
  exact inv_anti₀ (by positivity) (le_of_not_ge hi)
end Thin

theorem all_ultra {l : Filter ι} {p : ι → Prop}
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l → ∀ᶠ i in (u : Filter ι), p i) :
    ∀ᶠ i in l, p i := by
  by_contra ha
  have hb : ∃ᶠ i in l, ¬p i := fun hv ↦ ha (hv.mono fun _ he ↦ not_not.mp he)
  have := frequently_iff_neBot.mp hb
  let u := Ultrafilter.of (l ⊓ 𝓟 {i | ¬p i})
  have hu : (u : Filter ι) ≤ l ⊓ 𝓟 {i | ¬p i} := Ultrafilter.of_le _
  have hv : ∀ᶠ i in (u : Filter ι), ¬p i := le_principal_iff.mp (hu.trans inf_le_right)
  exact ((h u (hu.trans inf_le_left)).and hv).exists.elim fun _ ht ↦ ht.2 ht.1

end Packet

end RobustWave
