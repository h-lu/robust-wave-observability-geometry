module

public import Solution.RichColumns

/-! A common neighborhood of validity of the quotient identities for all smooth compatible columns. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
variable {α : Type*} {U : α → Vec (d+1) → ℝ} {S : Set X}
open Compatible


variable {L : Directions (d+1) d} {J : Straight R x} (W : Face B p r P L J)
  {O : Set (Vec (d+1))}

def Qualified (B : Body (d+1) X) (p : X) (O : Set V) (f : V → ℝ) :=
  Sm f ∧ ∃ a, Nice a ∧ Fits B 2 a ∧ EqOn f (view p a) O

namespace Face
include W

omit [IsManifold Iₘ ∞ X] in
theorem first_germ (hO : O ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, ∀ (f : V → ℝ) (a : X → ℝ),
    EqOn f (view p a) O → Nice a → f =ᶠ[𝓝 y] view p a ∧
      P.op f =ᶠ[𝓝 y] view p (op B a) := by
  filter_upwards [eventually_eventually_nhds.mpr hO,W.act.eventually_nhds] with y hy he f a hh ha
  have hg : f =ᶠ[𝓝 y] view p a := by
    filter_upwards [hy] with z hz
    exact hh hz
  exact ⟨hg,(P.op_germ hg).trans (he.mono fun _ ht ↦ ht.2 a ha)⟩

theorem walls (hO : O ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, R y = 0 → ∀ f, Qualified B p O f →
    f y = 0 ∧ P.op f y = 0 ∧ P.op (P.op f) y = 0 := by
  filter_upwards [W.first_germ hO,W.profile.near,W.act] with y hy ht hP hz f hf
  obtain ⟨_,a,ha,hc,he⟩ := hf
  have hw := W.factor.zero (ht.eval.symm.trans hz)
  obtain ⟨hh,hh'⟩ := hy f a he ha
  rw [hh.eq_of_nhds,hh'.eq_of_nhds,(P.op_germ hh').eq_of_nhds]
  exact ⟨hc.zero _ hw,hc.down.zero _ hw,(hP.2 _ (smooth W.body ha)).trans (hc.down.down.zero _ hw)⟩

theorem restore (hO : O ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, ∀ f, Qualified B p O f →
    (R*J.divide f) y = f y ∧ (R*secondPart P J f) y = P.op f y ∧
      (R*thirdPart P J f) y = P.op (P.op f) y := by
  filter_upwards [J.restore,J.foot_tend.eventually (W.walls hO),J.vanishes] with y hy he hz f hf
  obtain ⟨ha,hb,hc⟩ := he hz f hf
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,secondPart,thirdPart,hy _ hf.1,
    hy _ (P.op_reg hf.1),hy _ (P.op_reg (P.op_reg hf.1)),ha,hb,hc]
  simp

theorem usable (hO : O ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, ∀ f g, Qualified B p O f → Qualified B p O g →
    Proper P R y (stack P J f g) ∧ raw R (stack P J f g) y = initial f g y ∧
    R * J.divide f =ᶠ[𝓝 y] f ∧ R * J.divide g =ᶠ[𝓝 y] g ∧
    R * secondPart P J f =ᶠ[𝓝 y] P.op f := by
  filter_upwards [(W.restore hO).eventually_nhds] with y hy f g hf hg
  have h₀ {u} (hu : Qualified B p O u) : R * J.divide u =ᶠ[𝓝 y] u :=
    hy.mono fun _ h ↦ (h _ hu).1
  have h₁ {u} (hu : Qualified B p O u) : R * secondPart P J u =ᶠ[𝓝 y] P.op u :=
    hy.mono fun _ h ↦ (h _ hu).2.1
  have h₂ : R * thirdPart P J f =ᶠ[𝓝 y] P.op (P.op f) := hy.mono fun _ h ↦ (h _ hf).2.2
  have h {u} (hu : Qualified B p O u) : Link P R y (J.divide u) (secondPart P J u) :=
    ⟨J.reg hu.1,J.reg (P.op_reg hu.1),(h₁ hu).trans (P.op_germ (h₀ hu)).symm⟩
  exact ⟨⟨h hf,⟨(h hf).next,J.reg (P.op_reg (P.op_reg hf.1)),h₂.trans
    (P.op_germ (h₁ hf)).symm⟩,h hg⟩,Prod.ext ((standard _).long_germ (h₀ hf))
      ((standard _).short_germ (h₀ hg)),h₀ hf,h₀ hg,h₁ hf⟩
end Face

end Recovery

end RobustWave
