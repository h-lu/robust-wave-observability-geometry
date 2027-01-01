module

public import Solution.JetBudget

/-! A fixed positive tolerance independent of the chosen launch window and mass. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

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
variable (D : Modes hB 1) (Y : Atlas B) (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p
open Select
variable {D Y A} {C : Pencil (d+1)} {Z : Fin k → Column D M T}
  {H K L l s δ : ℝ}


omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold Iₘ ∞ X]
  [MeasurableSpace X] in
theorem fitted (hd : 2 ≤ d+1) : ∃ C : Pencil (d+1), ∃ s, Fitted C s := by
  let C : Pencil (d+1) := ⟨axis 0,by simp [axis],hd,1/4,⟨by norm_num,le_rfl⟩,1,le_rfl,0⟩
  let a := Screen.charge (d+1) C.r
  have ha : 0 ≤ a := Screen.charge_nonneg _ _
  refine ⟨C,1/104/(a+1),rfl,rfl,by positivity,?_⟩
  change a * (1/104/(a+1)) ≤ _
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem mask_launch (Y : Atlas B)
    (hZ : ∀ i, confines (Z i) Y S) (hS : IsOpen S) (hq : q ∈ S) :
    ∃ χ : X → ℝ, Nice χ ∧ Supported S χ ∧ χ =ᶠ[𝓝 q] 1 ∧
      ∀ i N t, ∀ z ∈ B.D, χ z * (Z i).wave Y N (t,z) = (Z i).wave Y N (t,z) := by
  choose K hK hc ht using hZ
  let U := insert q (⋃ i, K i)
  have hu : IsClosed U := ((isCompact_iUnion hc).insert q).isClosed
  have hs : U ⊆ S := insert_subset hq (iUnion_subset hK)
  let := ChartedSpace.locallyCompactSpace (Vec (d+1)) X
  obtain ⟨χ,hz,he,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed Iₘ
    hS.isClosed_compl hu (disjoint_compl_left.mono_right hs) (n := ⊤)
  refine ⟨χ,χ.contMDiff,fun _ hn ↦ hz.filter_mono (nhds_le_nhdsSet hn),
    he.filter_mono (nhds_le_nhdsSet (mem_insert ..)),fun i N t z h ↦ ?_⟩
  by_cases hk : z ∈ K i
  · have hu : z ∈ U := Or.inr (mem_iUnion_of_mem i hk)
    have ho : χ z = 1 := (show ∀ᶠ w in 𝓝 z, χ w = 1 from he.filter_mono (nhds_le_nhdsSet hu)).self_of_nhds
    rw [ho,one_mul]
  rw [ht i N t z h hk,mul_zero]

end Recovery.Compass

end RobustWave
