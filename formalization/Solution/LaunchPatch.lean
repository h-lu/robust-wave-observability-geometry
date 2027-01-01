module

public import Solution.SmallPencil

/-! Masked lists on spatial patches with small oscillation of a prescribed height. -/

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
variable {C : Pencil (d+1)} {φ : X → ℝ} {O : Set X} {η s : ℝ}


structure Patch (D : Modes hB 1) (Y : Atlas B) (M T : ℝ) (A : Compass B r)
    (C : Pencil (d+1)) (s : ℝ) (φ : X → ℝ) (O : Set X) (η : ℝ) where
  k : ℕ
  Z : Fin k → Column D M T
  a : ℝ
  χ : X → ℝ
  reg : Nice χ
  close : ∀ z, ¬ χ =ᶠ[𝓝 z] 0 → z ∈ O ∧ |a-φ z| ≤ η
  exactOn : ∀ i N t, ∀ z ∈ B.D, χ z * (Z i).wave Y N (t,z) = (Z i).wave Y N (t,z)
  U : Set X
  ho : IsOpen U
  home : ∀ z ∈ U, χ =ᶠ[𝓝 z] 1
  H : ℝ
  K : ℝ
  δ : ℝ
  hp : 0 < H
  kp : 0 < K
  dp : 0 < δ
  ctrl : ∀ᶠ N : ℝ in atTop, ∀ t : ℝ, |t| ≤ (N^8)⁻¹ → ∀ z ∈ U,
    Reaches D Y A Z K N t ((chartAt (Vec (d+1)) A.p) z)
  tune : ∀ z ∈ U, ∀ N l : ℝ, |l| ≤ δ → |N*l| ≤ δ →
    A.Settled C s H δ N l ((chartAt (Vec (d+1)) A.p) z)

theorem patch (h : Room M T) (hC : Fitted C s) (hO : IsOpen O) (hφ : Continuous φ)
    (hη : 0 < η) (hq : q ∈ B.D) (hz : q ∈ A.zone) (hq' : q ∈ O) :
    ∃ P : Patch D Y M T A C s φ O η, q ∈ P.U := by
  let S := O ∩ {z | |φ q-φ z| < η}
  have hs : IsOpen S := hO.inter (isOpen_lt (continuous_const.sub hφ).abs continuous_const)
  have hx : q ∈ S := ⟨hq',by simp [hη]⟩
  have he := (cₐ).left_inv hz.1
  have ht : A.ready ((cₐ) q) := hz.2
  obtain ⟨k,Z,hZ,K,hK,V₁,h₁,hc⟩ := launch D Y A h
    (show S ∈ 𝓝 ((cₐ).symm ((cₐ) q)) by rw [he];exact hs.mem_nhds hx) ht (he.symm ▸ hq)
  obtain ⟨χ,hχ,hχ',hχ₀,hχ₁⟩ := mask_launch Y hZ hs hx
  obtain ⟨H,δ,hH,hδ,V₂,h₂,hd⟩ := ht.atPoint.settled hC.null hC.pos
  have hm : ∀ᶠ z in 𝓝 q, χ =ᶠ[𝓝 z] 1 ∧ (cₐ) z ∈ V₁ ∧ (cₐ) z ∈ V₂ :=
    hχ₀.eventuallyEq_nhds.and (((cₐ).continuousAt hz.1).eventually_mem (inter_mem h₁ h₂))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hm
  refine ⟨⟨k,Z,φ q,χ,hχ,fun z hn ↦ ?_,hχ₁,U,ho,fun z h ↦ (hU h).1,
    H,K,δ,hH,hK,hδ,?_,?_⟩,hu⟩
  · have h' : z ∈ S := by_contra fun h ↦ hn (hχ' z h)
    exact ⟨h'.1,le_of_lt h'.2⟩
  · exact hc.mono fun N hh t ht z hz ↦ hh t ht _ (hU hz).2.1
  exact fun z hz ↦ hd _ (hU hz).2.2

end Recovery.Compass

end RobustWave
