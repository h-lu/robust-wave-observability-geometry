module

public import Solution.OutwardLength
public import Solution.UnitNormal

/-! The normal geodesic map from a wall level set, augmented by its base height for ambient local inversion. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable {ρ σ : Vec d → ℝ} {q : X} {b : Vec d × ℝ}

def shoot (B : Body d X) (p : X) (ρ : Vec d → ℝ) (b : Vec d × ℝ) : Phase d :=
  (b.1,b.2 • unitOut B p ρ b.1)

def alongNormal (A : Flight B p x) (ρ : Vec d → ℝ) (b : Vec d × ℝ) :=
  A.pos (shoot B p ρ b,1)

def collarMap (A : Flight B p x) (ρ : Vec d → ℝ) (b : Vec d × ℝ) :=
  (A.alongNormal ρ b,ρ b.1)

theorem Prepared.normal_zero (h : A.Prepared y) (ρ : Vec d → ℝ) :
    A.alongNormal ρ (y,0) = y := by
  simp only [alongNormal,shoot,zero_smul,pos,h.still]

theorem Prepared.collar_zero (h : A.Prepared y) (hb : Boundary B p ρ y) :
    A.collarMap ρ (y,0) = (y,0) := Prod.ext (h.normal_zero ρ) hb.2.2.1

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem normal_reg (A : Flight B p x) (ha : b.1 ∈ (chartAt (Vec d) p).target)
    (hρ : Sm ρ) (hn : fderiv ℝ ρ b.1 ≠ 0) :
    SmAt (A.alongNormal ρ) b :=
  A.pos_reg.contDiffAt.comp b (f:=fun c ↦ (shoot B p ρ c,1))
    ((contDiffAt_fst.prodMk (contDiffAt_snd.smul
      ((hB.unit_reg ha hρ.contDiffAt hn).comp b (f:=Prod.fst) contDiffAt_fst))).prodMk
        contDiffAt_const)

theorem collar_reg (A : Flight B p x) (hb : Boundary B p ρ y) :
    ∀ᶠ b in 𝓝 (y,(0:ℝ)), SmAt (A.collarMap ρ) b := by
  have ht : ∀ᶠ z in 𝓝 y, z ∈ (chartAt (Vec d) p).target ∧ fderiv ℝ ρ z ≠ 0 :=
    ((chartAt (Vec d) p).open_target.eventually_mem hb.1).and
      ((hb.2.1.continuous_fderiv (by simp)).continuousAt.eventually
        (isOpen_ne.mem_nhds hb.2.2.2.1))
  filter_upwards [continuousAt_fst.eventually ht] with b h
  exact (A.normal_reg hB h.1 hb.2.1 h.2).prodMk (hb.2.1.comp contDiff_fst).contDiffAt

theorem shoot_df (hb : Boundary B p ρ y) (b : Vec d × ℝ) :
    fderiv ℝ (shoot B p ρ) (y,0) b = (b.1,b.2 • unitOut B p ρ y) := by
  have hr := hB.unit_reg hb.1 hb.2.1.contDiffAt hb.2.2.2.1
  have hf := ((hr.differentiableAt (by simp)).hasFDerivAt.comp (y,(0:ℝ))
    (ContinuousLinearMap.fst ℝ (Vec d) ℝ).hasFDerivAt)
  have hs := (ContinuousLinearMap.snd ℝ (Vec d) ℝ).hasFDerivAt (x:=(y,0))
  have hd := (ContinuousLinearMap.fst ℝ (Vec d) ℝ).hasFDerivAt.prodMk (hs.smul hf)
  have he := DFunLike.congr_fun hd.fderiv b
  simp only [show ContinuousLinearMap.snd ℝ (Vec d) ℝ (y,0) = 0 from rfl,zero_smul,zero_add] at he
  exact he

end Flight

end Rays

end RobustWave
