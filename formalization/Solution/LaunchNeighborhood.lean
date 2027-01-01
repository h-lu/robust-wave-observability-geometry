module

public import Solution.LaunchColumns

/-! Choosing one small window for a finite list and preserving simultaneous tests on an open spatial neighborhood. -/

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {D : Modes hB 1} {T M N t : ℝ}


structure Shield (B : Body (d+1) X) (S : Set X) (q : X) where
  χ : X → ℝ
  reg : Nice χ
  home : {z | χ z = 0} ∈ 𝓝 q
  L : ℝ
  pos : 0 < L
  speed : ∀ z ∈ B.D, gradDot B χ χ z ≤ L^2
  K : Set X
  compact : IsCompact K
  sub : K ⊆ S
  clear : ∀ y ∉ K, χ y = 1

omit [BorelSpace X] [SecondCountableTopology X] in
theorem shield (hB : Admissible B) (hS : S ∈ 𝓝 q) : Nonempty (Shield B S q) := by
  obtain ⟨ψ,_,hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=Iₘ) q).mem_iff.mp hS
  let χ := fun z ↦ 1 - ψ z
  have hh : Nice χ := contMDiff_const.sub ψ.contMDiff
  obtain ⟨C,hC⟩ := hB.2.1.exists_bound_of_continuousOn
    (hB.gradDot_smooth hh hh).continuous.continuousOn
  refine ⟨χ,hh,?_,|C|+1,by positivity,?_,tsupport ψ,ψ.hasCompactSupport,hψ,?_⟩
  · filter_upwards [ψ.eventuallyEq_one] with y hy
    exact sub_eq_zero.mpr hy.symm
  · intro z hz
    apply (le_trans (le_abs_self _) (by simpa using hC _ hz : |gradDot B χ χ z| ≤ C)).trans
    nlinarith [le_abs_self C,sq_nonneg |C|]
  intro y hy
  rw [show χ y = 1 - ψ y from rfl,(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds,Pi.zero_apply,sub_zero]

def confines (C : Column D M T) (Y : Atlas B) (S : Set X) :=
  ∃ K ⊆ S, IsCompact K ∧ ∀ N t, ∀ q ∈ B.D, q ∉ K → C.wave Y N (t,q) = 0

theorem list_launch (D : Modes hB 1) (Y : Atlas B) (h : Room M T) (W : Shield B S q)
    (Z : Fin k → H₁ × Bool) (hz : ∀ i, (Z i).1 ∈ enabled hB {z | W.χ z = 0})
    {E : ((Fin k → H₁ × H₁) × V) → Prop}
    (he : ∀ᶠ z in 𝓝 (initPair Z,x), E z) :
    ∃ C : Fin k → Column D M T, (∀ i, confines (C i) Y S) ∧ ∃ U ∈ 𝓝 x,
      ∀ᶠ N : ℝ in atTop, ∀ t : ℝ, |t| ≤ (N^8)⁻¹ → ∀ y ∈ U,
        E ((fun i ↦ (C i).data N t), y) := by
  obtain ⟨A,hA,U,hU,ha⟩ := mem_nhds_prod_iff.mp he
  let I (j : ℕ) := fun i ↦ separate (D.average (Modes.window j) (Z i).1 0) (Z i).2
  have hi : Tendsto I atTop (𝓝 (initPair Z)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hl := D.soft_initial (Z i).1
    simp only [I,initPair,separate]
    split
    · exact tendsto_const_nhds.prodMk_nhds hl
    exact hl.prodMk_nhds tendsto_const_nhds
  have hs := Modes.window_limit
  have hr : Tendsto (fun j ↦ W.L*((Modes.window j).rOut+(Modes.window j).rOut)) atTop (𝓝 0) := by
    simpa using (hs.add hs).const_mul W.L
  have hm := zero_lt_one.trans_le h.size
  obtain ⟨j,hj,h₁,h₂⟩ := ((hi.eventually (interior_mem_nhds.mpr hA)).and ((hs.eventually (ge_mem_nhds hm)).and
    (hr.eventually (ge_mem_nhds zero_lt_one)))).exists
  let C (i) : Column D M T :=
    ⟨(Z i).1,(Z i).2,Modes.window j,Modes.window j,h,h₁⟩
  have ht : Tendsto (fun z : ℝ × ℝ ↦ fun i ↦ (C i).data z.1 z.2) launchFilter (𝓝 (I j)) :=
    tendsto_pi_nhds.mpr fun i ↦ (C i).limit
  refine ⟨C,?_,U,hU,?_⟩
  · intro i
    refine ⟨W.K,W.sub,W.compact,fun N t y hy hv ↦ ?_⟩
    exact (C i).quiet Y N t W.reg W.pos W.speed (hz i) hy (h₂.trans_eq (W.clear _ hv).symm)
  filter_upwards [launch_iff.mp (ht.eventually (show A ∈ 𝓝 (I j) from
    mem_interior_iff_mem_nhds.mp hj))] with N hn t hh y hy
  exact ha ⟨hn t hh,hy⟩

end Recovery

end RobustWave
