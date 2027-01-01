module

public import Solution.ImplicitGerm
public import Solution.ProjectionOrder

/-! A nondegenerate null tangent can be continued smoothly as both the metric and the test covector vary. -/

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

abbrev Site (d : ℕ) := ℝ × Vec d
abbrev Cov (d : ℕ) := Site d →L[ℝ] ℝ
abbrev Data (d : ℕ) := Vec d × Cov d
abbrev Joint (d : ℕ) := Site d × Site d
abbrev Jet (d : ℕ) := Joint d →L[ℝ] ℝ


variable {l : Cov d} {a : Data d}

def Light (B : Body d X) (p : X) (x : Vec d) (l : Cov d) (v : Vec d) :=
  gForm B p x v v = 1 ∧ l (1,v) = 0

def Flex (B : Body d X) (p : X) (x : Vec d) (l : Cov d) (v : Vec d) :=
  Light B p x l v ∧ ∃ u, gForm B p x v u = 0 ∧ l (0,u) ≠ 0

def adjust (v u : Vec d) (b : ℝ × ℝ) := v + (b.1 • v + b.2 • u)

def twoEquations (B : Body d X) (p : X) (v u : Vec d) (b : Data d × (ℝ × ℝ)) :=
  (gForm B p b.1.1 (adjust v u b.2) (adjust v u b.2) / 2, b.1.2 (1,adjust v u b.2))

theorem adjust_reg (v u : Vec d) : Sm (adjust v u) :=
  contDiff_const.add ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const))

@[simp] theorem adjust_zero (v u : Vec d) : adjust v u 0 = v := by simp [adjust]

theorem adjust_df (v u : Vec d) (b : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ adjust v u (t • b)) (b.1 • v + b.2 • u) 0 := by
  simpa only [adjust,smul_add,smul_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
    affine_rate v (b.1 • v + b.2 • u)

theorem two_reg (hB : Admissible B) (hx : x ∈ (chartAt (Vec d) p).target)
    (v u : Vec d) (l : Cov d) :
    ∀ᶠ b in 𝓝 ((x,l),(0:ℝ × ℝ)), SmAt (twoEquations B p v u) b := by
  have ht : ContinuousAt (fun b : Data d × (ℝ × ℝ) ↦ b.1.1) ((x,l),0) := continuousAt_fst.fst
  filter_upwards [ht.eventually ((chartAt (Vec d) p).open_target.eventually_mem hx)] with b hb
  have h := ((adjust_reg v u).comp (contDiff_snd (E:=Data d))).contDiffAt (x:=b)
  have hg := (hB.form_smooth hb).comp b (f:=fun b ↦ b.1.1) contDiffAt_fst.fst
  exact (((hg.clm_apply h).clm_apply h).div_const _).prodMk
    (contDiffAt_fst.snd.clm_apply (contDiffAt_const.prodMk h))

theorem two_df (hB : Admissible B) (hx : x ∈ (chartAt (Vec d) p).target)
    (hv : Light B p x l v) (hu : gForm B p x v u = 0) (b : ℝ × ℝ) :
    fderiv ℝ (twoEquations B p v u) ((x,l),0) (0,b) =
      (b.1,b.1*l (0,v)+b.2*l (0,u)) := by
  have hf := along (two_reg hB hx v u l).self_of_nhds (0,b)
  have hd := adjust_df v u b
  have h₁ := (((hasDerivAt_const (0:ℝ) (gForm B p x)).clm_apply hd).clm_apply hd).div_const 2
  have h₂ := l.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk hd)
  simp only [twoEquations,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add] at hf
  have hh := hf.unique (h₁.prodMk h₂)
  simp only [zero_smul,adjust_zero,zero_apply,zero_add,map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,hv.1,hu,(gForm_symm B p x u v).trans hu] at hh
  have he : ((0:ℝ),b.1 • v + b.2 • u) = b.1 • ((0:ℝ),v) + b.2 • ((0:ℝ),u) := by simp
  rw [hh,he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  congr 1
  ring

end Rays

end RobustWave
