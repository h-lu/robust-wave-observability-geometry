module

public import Solution.SlabGlue

/-! Verification at the nonsmooth interface via the actual vanishing second derivatives. The identity holds on the full open strip. -/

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

theorem box_local {f : Flat d → ℝ} (hf : Local (d:=d) f z) (Ω : Set (Vec d)) :
    Lorentz.box (flat Ω) f z =
      (∑ j : Fin d, δ₂ (0,axis j) (0,axis j) f z) - δ₂ (1,0) (1,0) f z := by
  obtain ⟨g,hg,he⟩ := hf.extend
  have hs : Sm g := by
    simpa +instances only [←modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiff_iff_contDiff]
      using hg
  have hd (v : Flat d) : δ₂ v v f z = δ₂ v v g z := (word_congr he [v,v]).eq_of_nhds
  rw [(box_germ (flat Ω) he).eq_of_nhds,←Aperture.Cut.scalar_pde Ω hs,Layers.scalar_formula hs]
  simp only [hd]

namespace Batch
variable (Q : Batch P) (Ω : Set (Vec d)) (u : Coeff P)

theorem supports (hz : z ∈ strip P) (he : z.2 ∉ P.D) : Q.sol Ω u z = 0 :=
  zero_else (le_of_not_gt fun hh ↦ he (P.loc _ (le_of_lt hz) hh.le)) _

namespace Repaired
variable {Q Ω u} (h : Q.Repaired Ω u) (hΩ : SmoothDomain Ω)
include h hΩ

theorem strip_box (hz : z ∈ strip P) :
    Lorentz.box (flat Ω) (Q.sol Ω u) z = Q.V Ω u z * Q.sol Ω u z := by
  rcases lt_or_ge 0 (P.h z) with he|he
  · have hw : Q.sol Ω u =ᶠ[𝓝 z] Q.fixedWave Ω u := zero_inside P.cont he _
    have hv : Q.deltaV Ω u =ᶠ[𝓝 z] Q.changeV Ω u := zero_inside P.cont he _
    rw [(box_germ (flat Ω) hw).eq_of_nhds,hw.eq_of_nhds,V,Pi.add_apply,hv.eq_of_nhds]
    exact (h.equation hΩ ⟨le_of_lt hz,he⟩).2.2
  · have hd (v : Flat d) : δ₂ v v (Q.sol Ω u) z = 0 :=
      ((h.glue_wave hΩ).words hz [v,v]).trans (zero_else he _)
    rw [box_local (loc_of_strip (h.wave_reg hΩ) hz)]
    simp only [hd,Finset.sum_const_zero,sub_zero]
    rw [sol,zero_else he,mul_zero]

theorem nontrivial (hD : P.D ⊆ Ω) : ¬ EqOn (Q.sol Ω u) 0 (J (P.b+P.a/2) ×ˢ (flat Ω).D) := by
  intro he
  let x : Flat d := (0,P.p)
  have ht : |x.1| < P.b+P.a/2 := by simp [x]; linarith [P.time,P.margin]
  have hi : 0 < P.h x := P.margin.trans (P.core x (by simpa [x] using P.radius.le))
  have hx : P.Active x := ⟨ht.le.trans (by linarith [P.margin]),hi⟩
  apply h.nonzero hΩ hx
  have ht' : Continuous (fun z : Flat d ↦ |z.1|) := continuous_fst.abs
  filter_upwards [ht'.continuousAt.eventually_lt continuousAt_const ht,zero_inside P.cont hi
    (Q.fixedWave Ω u)] with y hy hh
  rw [←hh]
  have hy' : y.1 ∈ J (P.b+P.a/2) := abs_le.mp hy.le
  by_cases hm : y.2 ∈ (flat Ω).D
  · exact he ⟨hy',hm⟩
  · exact Q.supports Ω u (in_strip P y hy') (fun hy ↦ hm (subset_closure (hD hy)))
end Repaired
end Batch

end Packet

end RobustWave
