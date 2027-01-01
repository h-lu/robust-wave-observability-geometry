module

public import Solution.EdgeJets

/-! Extension on an open strip strictly containing the entire target slab. -/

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
def strip (P : Region d) := {x : Flat d | |x.1| < P.b+P.a}

theorem open_strip (P : Region d) : IsOpen (strip P) :=
  isOpen_lt continuous_fst.abs continuous_const

theorem in_strip (P : Region d) (x : Flat d) (hx : x.1 ∈ J (P.b+P.a/2)) :
    x ∈ strip P := by
  change |x.1| < _
  linarith [abs_le.mpr hx,P.margin]

theorem edge_of {v : Ultrafilter (Flat d)} (hz : z ∈ strip P) (he : P.h z ≤ 0)
    (hv : ↑v ≤ 𝓝 z) (hy : ∀ᶠ y in v, 0 < P.h y) : Edge P z v := by
  refine ⟨he,hv,?_⟩
  filter_upwards [hy,((open_strip P).eventually_mem hz).filter_mono hv] with y hi hu
  exact ⟨le_of_lt hu,hi⟩

theorem loc_of_strip {f : Flat d → ℝ} (hf : ContDiffOn ℝ ∞ f (strip P)) (hz : z ∈ strip P) :
    Local (d:=d) f z := by
  filter_upwards [(open_strip P).eventually_mem hz] with y hy
  simpa +instances only [←modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
    using hf.contDiffAt ((open_strip P).mem_nhds hy)

namespace Batch
variable (Q : Batch P) (Ω : Set (Vec d)) (u : Coeff P)

def sol := byZero P.h (Q.fixedWave Ω u)
def deltaV := byZero P.h (Q.changeV Ω u)
def V := Q.bg + Q.deltaV Ω u

namespace Repaired
variable {Q Ω u} (h : Q.Repaired Ω u) (hΩ : SmoothDomain Ω)
include h hΩ

theorem glue_wave : Glues (strip P) P.h (Q.fixedWave Ω u) where
  region := open_strip P
  cont := P.cont
  inside _ hx he := flat_local (h.equation hΩ ⟨le_of_lt hx,he⟩).1
  side _ hx he _ hv hy := (edge_of hx he hv hy).wave hΩ h.chosen

theorem glue_shift : Glues (strip P) P.h (Q.changeV Ω u) where
  region := open_strip P
  cont := P.cont
  inside _ hx he := flat_local (h.equation hΩ ⟨le_of_lt hx,he⟩).2.1
  side _ hx he _ hv hy := (edge_of hx he hv hy).shift hΩ h.chosen

theorem wave_reg : ContDiffOn ℝ ∞ (Q.sol Ω u) (strip P) := (h.glue_wave hΩ).smooth
theorem change_reg : ContDiffOn ℝ ∞ (Q.deltaV Ω u) (strip P) := (h.glue_shift hΩ).smooth
theorem pot_reg : ContDiffOn ℝ ∞ (Q.V Ω u) (strip P) :=
  contDiffOn_const.add (h.change_reg hΩ)
end Repaired
end Batch

end Packet

end RobustWave
