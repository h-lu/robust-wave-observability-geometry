module

public import Solution.IndependentRows

/-! Localized initial data yield all the independent spatial columns required by the wall tests. -/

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


def Supported (S : Set X) (a : X → ℝ) := ∀ q ∉ S, a =ᶠ[𝓝 q] 0

def Rich (B : Body (d+1) X) (p : X) (x : V) (U : α → V → ℝ) :=
  ∃ (k : ℕ) (S : Set X), S ∈ 𝓝 ((chartAt (Vec (d+1)) p).symm x) ∧
    ∀ a, Nice a → Fits B k a → Supported S a → ∃ i, Coupled B p x 9 (U i) a

variable [T2Space X]

omit [MeasurableSpace X] in
theorem localize (hx : x ∈ (cₚ).target) (hS : S ∈ 𝓝 ((cₚ).symm x)) (hg : Sm g) :
    ∃ a : X → ℝ, Nice a ∧ Supported S a ∧ view p a =ᶠ[𝓝 x] g := by
  let c := cₚ
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I:=Iₘ) (c.symm x)).mem_iff.mp (inter_mem hS (c.open_source.mem_nhds (c.map_target hx)))
  let a (q : X) := χ q * g (c q)
  refine ⟨a,?_,?_,?_⟩
  · refine contMDiff_of_tsupport fun q hq ↦ ?_
    have ht : q ∈ tsupport χ := tsupport_smul_subset_left (f := (χ : X → ℝ)) (g := g ∘ c) hq
    exact χ.contMDiffAt.mul (hg.contDiffAt.contMDiffAt.comp q (chart_smooth (hχ ht).2))
  · intro q hq
    exact notMem_tsupport_iff_eventuallyEq.mp fun ht ↦
      hq (hχ (tsupport_smul_subset_left (f := (χ : X → ℝ)) (g := g ∘ c) ht)).1
  filter_upwards [c.open_target.mem_nhds hx,(c.symm.continuousAt hx).eventually χ.eventuallyEq_one]
    with y hy ht
  change χ (c.symm y) * g (c (c.symm y)) = g y
  rw [ht,Pi.one_apply,one_mul,c.right_inv hy]

theorem Rich.interior (h : Rich B p x U) (hx : x ∈ (cₚ).target) (hq : (cₚ).symm x ∈ interior B.D) :
    Covers (freeArray U x) := by
  obtain ⟨k,S,hS,hU⟩ := h
  apply free_spans
  intro z
  obtain ⟨g,hg,he⟩ := (Directions.standard_free x).long z
  obtain ⟨a,ha,hs,hh⟩ := localize hx (inter_mem hS (isOpen_interior.mem_nhds hq)) hg
  have hc := off_wall B (f:=a) (fun q hq ↦ hs q fun he ↦ hq.2 he.2) k
  obtain ⟨i,hi⟩ := hU _ ha hc (fun q hn ↦ hs q fun ht ↦ hn ht.1)
  exact ⟨i,((standard _).long_germ ((hi.germ.germ.self_of_nhds hq).trans hh)).trans he⟩

variable {L : Directions (d+1) d} {J : Straight R x}

theorem Rich.power (h : Rich B p x U) (W : Face B p r P L J) (hg : Sm g) (j : ℕ) :
    ∃ i a, Nice a ∧ Same R x (view p a) g ∧ Coupled B p x 9 (U i) (r^(2*j+1)*a) := by
  obtain ⟨k,S,hS,hU⟩ := h
  obtain ⟨b,hb,hs,hh⟩ := localize W.profile.target hS hg
  obtain ⟨a,ha,he,hc,h₀⟩ := odd_data W.body W.factor hb j k
  have hz : Supported S (r^(2*j+1)*a) := by
    intro q hn
    filter_upwards [h₀ q (hs q hn)] with y hy
    simp [hy]
  obtain ⟨i,hi⟩ := hU _ ((W.factor.reg.pow _).mul ha) hc hz
  refine ⟨i,a,ha,?_,hi⟩
  filter_upwards [hh,W.profile.near] with y hy ht hr
  exact (he (W.factor.zero (ht.eval.symm.trans hr))).trans hy

theorem Rich.independent (h : Rich B p x U) (W : Face B p r P L J) (hl : L.Free x) :
    Independent P J L U := by
  constructor
  · intro z
    obtain ⟨g,hg,he⟩ := hl.long z
    obtain ⟨i,a,ha,ht,hc⟩ := h.power W hg 0
    have hc' := hc.turn (b:=r*a) (by simp)
    exact ⟨i,(W.low ha hc' hg ht).trans he⟩
  · intro b
    obtain ⟨g,hg,he⟩ := hl.short ((-4:ℝ)⁻¹ • b)
    obtain ⟨i,a,ha,ht,hc⟩ := h.power W hg 1
    obtain ⟨h₁,h₂⟩ := W.middle ha hc hg ht
    refine ⟨i,W.first_zero (k:=0) ha hc,?_,?_⟩
    · rw [h₁,he,smul_inv_smul₀ (by norm_num)]
    have he' : g x = (-4:ℝ)⁻¹ * b.1 := congrArg Prod.fst he
    rw [h₂,he']
    ring
  intro c
  obtain ⟨i,a,ha,ht,hc⟩ := h.power W (g:=fun _ ↦ c/64) contDiff_const 2
  obtain ⟨h₁,h₂,_⟩ := W.highest ha hc
  have hh : a ((cₚ).symm x) = c/64 := ht.self_of_nhds W.tangent.edge
  exact ⟨i,W.first_zero (k:=2) ha hc,h₁,by rw [h₂,hh]; ring⟩

end Recovery

end RobustWave
