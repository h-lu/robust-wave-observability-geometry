module

public import Solution.OpticalRoots

/-! Smooth initial velocity data at either root, with an open set of freely prescribable directions. -/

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

variable {a a₀ c : Phase d} {z : View d} {ρ : Vec d → ℝ}
open scoped Classical
variable {l : Vec d →L[ℝ] ℝ} {σ : ℝ}

namespace Optics
variable {ξ : Vec d} {u₀ : Vec d}

def label (B : Body d X) (p : X) (x ξ : Vec d) := gForm B p x (toUnit B p x ξ)
def start (B : Body d X) (p : X) (x : Vec d) (ρ : Vec d → ℝ) (σ : ℝ) (a : Phase d) :=
  direction B p ρ a.2 (label B p x a.1) σ

structure Launch (B : Body d X) (p : X) (x v : Vec d) (ρ : Vec d → ℝ) : Prop where
  center : x ∈ (chartAt (Vec d) p).target
  unit : gForm B p x v v = 1
  smooth : Sm ρ
  zero : ρ x = 0
  cross : fderiv ℝ ρ x v ≠ 0

theorem Launch.nonzero (h : Launch B p x v ρ) : v ≠ 0 := by
  intro he
  exact h.cross (by rw [he,map_zero])

theorem Launch.normal (h : Launch B p x v ρ) : fderiv ℝ ρ x ≠ 0 := by
  intro he
  exact h.cross (by rw [he,zero_apply])

variable [IsManifold (Iₑ d) ∞ X]

omit [IsManifold (Iₑ d) ∞ X] in
theorem label_at (h : Launch B p x v ρ) : label B p x v = gForm B p x v := by
  simp only [label,toUnit,h.unit,Real.sqrt_one,inv_one,one_smul]

theorem label_smooth (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (hv : v ≠ 0) : SmAt (label B p x) v := by
  have ht : SmAt (fun a ↦ gForm B p x a a) v :=
    ((gForm B p x).contDiff.contDiffAt.clm_apply contDiffAt_id)
  have hp := gForm_pos B hx hv
  exact (gForm B p x).contDiff.contDiffAt.comp v
    (((ht.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul contDiffAt_id)

theorem label_center (B : Body d X) (hx : x ∈ (chartAt (Vec d) p).target)
    (hv : v ≠ 0) : rad B p ρ x (label B p x v) = component B p ρ x (label B p x v) ^2 := by
  rw [rad,label,raise_lower B hx,toUnit_unit B hx hv,sub_self,zero_add]

theorem Launch.discriminant (h : Launch B p x v ρ) :
    0 < rad B p ρ x (label B p x v) := by
  rw [label_center B h.center h.nonzero,component,label_at h,gForm_symm,normal_apply B h.center]
  exact sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero (normalScale_pos B h.center h.normal).ne')
    h.cross)

variable (hB : Admissible B)
include hB
theorem vary_sharp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {u : E → Vec d} {k : E → Vec d →L[ℝ] ℝ} (hu : SmAt u a) (hk : SmAt k a)
    (hc : u a ∈ (chartAt (Vec d) p).target) :
    SmAt (fun z ↦ sharp B p (u z) (k z)) a := by
  unfold sharp
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
    (((hB.inverse_smooth hc i j).comp a hu).mul (hk.clm_apply contDiffAt_const)).smul
      contDiffAt_const

theorem Launch.data (h : Launch B p x v ρ) (σ : ℝ) :
    ∀ᶠ a in 𝓝 (v,x), SmAt (start B p x ρ σ) a ∧
      a.2 ∈ (chartAt (Vec d) p).target ∧ fderiv ℝ ρ a.2 ≠ 0 ∧
      0 < rad B p ρ a.2 (label B p x a.1) := by
  let R (a : Phase d) := rad B p ρ a.2 (label B p x a.1)
  have hub : ∀ᶠ a in 𝓝 (v,x), a.2 ∈ (chartAt (Vec d) p).target ∧
      fderiv ℝ ρ a.2 ≠ 0 ∧ a.1 ≠ 0 :=
    (continuousAt_snd.eventually ((chartAt _ _).open_target.eventually_mem h.center)).and
     ((continuousAt_snd.eventually ((h.smooth.continuous_fderiv
       (by simp)).continuousAt.eventually_ne h.normal)).and (continuousAt_fst.eventually_ne h.nonzero))
  have hh : ∀ᶠ a in 𝓝 (v,x), SmAt R a ∧ (0 < R a → SmAt (start B p x ρ σ) a) := by
    filter_upwards [hub] with a ha
    have hl := (label_smooth B h.center ha.2.2).comp a (f:=Prod.fst) contDiffAt_fst
    have hn := (hB.unit_reg ha.1 h.smooth.contDiffAt ha.2.1).comp a (f:=Prod.snd) contDiffAt_snd
    have he := vary_sharp hB (u:=Prod.snd) contDiffAt_snd hl ha.1
    have hd := hl.clm_apply hn
    have hr : SmAt R a := (contDiffAt_const.sub (hl.clm_apply he)).add (hd.pow 2)
    exact ⟨hr,fun hp ↦ he.add (((contDiffAt_const.mul (hr.sqrt hp.ne')).sub hd).smul hn)⟩
  filter_upwards [hub,hh,hh.self_of_nhds.1.continuousAt.eventually
    (lt_mem_nhds h.discriminant)] with a ha he hp
  exact ⟨he.2 hp,ha.1,ha.2.1,hp⟩

end Optics

end Rays

end RobustWave
