module

public import Solution.UniformTensor

/-! Massive invisible waves on a compact interior support, for every sufficiently large real mass. The compact set is independent of the number of controlled derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {Ω : Set (Vec d)} {Q : Batch P} {u : Coeff P}
  {v : Ultrafilter (Flat d)} {z : Flat d}

open StarFront
variable {Z L K O : Set (Vec d)} {b : ℝ}

theorem region_massive (hΩ : SmoothDomain Ω) (hD : P.D ⊆ Ω) (hZ : Disjoint Z P.D)
    (hL : P.D ⊆ L) (k : ℕ) : Massive (flat Ω) P.b Z L k := by
  have h₁ := outer_iff.mp ((outer_repair P hΩ).and (outer_bound P hΩ k))
  obtain ⟨s,hs,hb,hp⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (h₁.and (parameters P))).exists
  obtain ⟨N₀,hN⟩ := Filter.eventually_atTop.1 (hb.and hp)
  refine ⟨s^2,N₀,P.a/2,sq_pos_of_pos hs,half_pos P.margin,?_⟩
  intro N hn
  obtain ⟨he,Q,hq⟩ := hN N hn
  obtain ⟨⟨u,hu⟩,hg⟩ := he Q hq
  refine ⟨Q.V Ω u,Q.sol Ω u,hu.invisible hΩ hD hZ,?_,Batch.Repaired.localized hL⟩
  have hh : (fun z ↦ Q.V Ω u z - N^2) = Q.deltaV Ω u := by
    funext z
    simp [Batch.V,Batch.bg,hq.1]
  rw [hh,show exp (-(s^2)*N) = Q.μ⁻¹ by rw [hq.2.2,hq.2.1,←exp_neg]; congr 1; ring]
  exact hg u hu

theorem interior_massive (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hne : K.Nonempty)
    (hc : Convex ℝ K) (hO : IsOpen O) (hk : K ⊆ O) (ho : O ⊆ Ω)
    (hb : 0 < b) (hr : b ≤ radius K) :
    ∃ A ⊆ O, IsCompact A ∧ ∀ Z, Disjoint Z A → ∀ L, A ⊆ L →
      ∀ k : ℕ, Massive (flat Ω) b Z L k := by
  obtain ⟨P,hp,hD⟩ := region_exists hΩ.1 hK hne hc hO hk hb hr
  subst b
  exact ⟨P.D,hD,P.compact,fun _ hZ _ hL k ↦ region_massive hΩ (hD.trans ho) hZ hL k⟩

end Packet

end RobustWave
