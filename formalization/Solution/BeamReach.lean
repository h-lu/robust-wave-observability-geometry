module

public import Solution.TraceControl

/-! Local support estimates for all sufficiently tight beams, including the divided fields. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


structure Aimed (D : Beam d) (z : Site d) : Prop where
  pos : 0 < D.K
  back : D.center = C.T.back (D.ξ,z)
  drift : |C.drift (D.ξ,z)| ≤ D.K⁻¹
  inner : 0 ≤ C.H z.2

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem off {T : Tube d} (h : C.Aimed D z)
    (he : ¬ C.close T (D.ξ,z) (D.ξ,b) D.K⁻¹) :
    D.wave T =ᶠ[𝓝 b] 0 := by
  refine (Beam.outside (D:=D) ?_).1
  simp only [Tube.place,Beam.knobs,inv_inv,norm_smul,Real.norm_eq_abs,abs_of_pos h.pos,h.back]
  rw [←div_lt_iff₀' h.pos,one_div]
  exact not_le.mp fun hl ↦ he ⟨rfl,hl⟩

structure Bound (ξ : Vec d) (a b : Site d) (c K : ℝ) : Prop where
  decay : ∀ D : Beam d, D.ξ = ξ → C.Aimed D a → -D.K⁻¹ ≤ C.H b.2 →
    ¬ C.divided D =ᶠ[𝓝 b] 0 → C.Control (ξ,a) (ξ,b) D.K⁻¹ c K
  single : ∀ D : Beam d, D.ξ = ξ → C.Aimed D a → -D.K⁻¹ ≤ C.H b.2 →
    K*(|b.1-a.1|+D.K⁻¹) < C.H a.2 → C.raw D =ᶠ[𝓝 b] D.wave C.T

theorem reach :
    ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ j in 𝓝 (C.v,C.o,C.o),
      C.Bound j.1 j.2.1 j.2.2 c K := by
  obtain ⟨c,hc,K,hK,hh⟩ := C.both hB
  have ht : Tendsto (fun j : Vec d × Site d × Site d ↦ ((j.1,j.2.1),(j.1,j.2.2)))
      (𝓝 (C.v,C.o,C.o)) (𝓝 ((C.v,C.o),(C.v,C.o))) :=
    (continuousAt_fst.prodMk_nhds continuousAt_snd.fst).prodMk_nhds
      (continuousAt_fst.prodMk_nhds continuousAt_snd.snd)
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [ht.eventually hh,ht.snd_nhds.eventually (C.vanishing hB)]
    with ⟨ξ,a,b⟩ hu hv
  dsimp only at *
  constructor
  · intro D he ha hb hn
    subst ξ
    obtain ⟨hd,hs⟩ := hu _ ha.inner hb ha.drift
    by_cases h : C.close C.T (D.ξ,a) (D.ξ,b) D.K⁻¹
    · exact hd h
    have he := C.off ha h
    by_cases hw : C.wall
    · by_cases h' : C.close C.S (D.ξ,a) (D.ξ,b) D.K⁻¹
      · exact (hs hw h').1
      apply (hn (hv D rfl ?_)).elim
      rw [raw,ite_eq_left hw]
      simpa only [sub_zero] using he.sub (C.off ha h')
    exact (hn (hv D rfl (by rw [raw,ite_eq_right hw]; exact he))).elim
  intro D he ha hb hl
  subst ξ
  rw [raw]
  split
  next hw =>
    have hs := (hu _ ha.inner hb ha.drift).2 hw
    have hd := C.off (T:=C.S) ha (fun h ↦ hl.not_ge (hs h).2)
    simpa only [sub_zero] using (EventuallyEq.refl _ (D.wave C.T)).sub hd
  exact EventuallyEq.rfl

end Scene

end Rays

end RobustWave
