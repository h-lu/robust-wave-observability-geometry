module

public import Solution.SmoothRun
public import Solution.SpatialRegular
public import Solution.VolumeConnection
public import Solution.Transport

/-! A smooth totalized flow of the geodesic equation on a coordinate patch, with an open set of agreement containing an entire interval of every sufficiently small initial velocity. -/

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


abbrev Phase (d : ℕ) := Vec d × Vec d
abbrev View (d : ℕ) := Phase d × ℝ

def spray (B : Body d X) (p : X) (a : Phase d) : Phase d :=
  (a.2,-gamma B p a.1 a.2 a.2)

variable [IsManifold (Iₑ d) ∞ X]

theorem gamma_smooth (hB : Admissible B) {a : Vec d × Vec d × Vec d}
    (hy : a.1 ∈ (chartAt (Vec d) p).target) :
    SmAt (fun b : Vec d × Vec d × Vec d ↦ gamma B p b.1 b.2.1 b.2.2) a := by
  have hd (i j k : Fin d) : SmAt
      (fun z ↦ fderiv ℝ (fun r ↦ metric B p r j k) z (axis i)) a.1 :=
    ((hB.metric_smooth hy j k).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  unfold gamma
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    ContDiffAt.sum fun l _ ↦ ?_
  have hu (i) : SmAt (fun b : Vec d × Vec d × Vec d ↦ b.2.1 i) a :=
    (show Vec d →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.contDiffAt.comp a (contDiffAt_snd.fst)
  have hv (i) : SmAt (fun b : Vec d × Vec d × Vec d ↦ b.2.2 i) a :=
    (show Vec d →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.contDiffAt.comp a (contDiffAt_snd.snd)
  exact ((((hu i).mul (hv j)).mul ((hB.inverse_smooth hy k l).comp a contDiffAt_fst)).mul
    ((((hd i j l).add (hd j i l)).sub (hd l i j)).comp a contDiffAt_fst) |>.div_const 2).smul
      contDiffAt_const

theorem spray_reg (hB : Admissible B) {a : Phase d}
    (hy : a.1 ∈ (chartAt (Vec d) p).target) : SmAt (spray B p) a :=
  contDiffAt_snd.prodMk ((gamma_smooth (a:=(a.1,a.2,a.2)) hB hy).comp a
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_snd))).neg

structure Flight (B : Body d X) (p : X) (x : Vec d) where
  ok : x ∈ (chartAt (Vec d) p).target
  motion : Run (spray B p) {(x,0)}

theorem flight (hB : Admissible B) (hx : x ∈ (chartAt (Vec d) p).target) :
    Nonempty (Flight B p x) := by
  suffices h : Nonempty (Run (spray B p) {(x,0)}) from h.elim fun g ↦ ⟨⟨hx,g⟩⟩
  apply run_exists isCompact_singleton
  rintro a (rfl : a = (x,0))
  exact (continuousAt_fst.eventually ((chartAt (Vec d) p).open_target.mem_nhds hx)).mono
    (fun _ h ↦ spray_reg hB h)

namespace Flight
omit [IsManifold (Iₑ d) ∞ X]
variable (A : Flight B p x)

def tr (z : View d) := A.motion.flow z.1 z.2
def pos (z : View d) := (A.tr z).1
def vel (z : View d) := (A.tr z).2

theorem regular : Sm A.tr := A.motion.reg
theorem pos_reg : Sm A.pos := A.regular.fst
theorem vel_reg : Sm A.vel := A.regular.snd

@[simp] theorem initial (a : Phase d) : A.tr (a,0) = a := A.motion.start _
@[simp] theorem pos_zero (a : Phase d) : A.pos (a,0) = a.1 := by simp [pos]
@[simp] theorem vel_zero (a : Phase d) : A.vel (a,0) = a.2 := by simp [vel]

def Valid (z : View d) : Prop := A.pos z ∈ (chartAt (Vec d) p).target ∧
  A.motion.V =ᶠ[𝓝 (A.tr z)] spray B p

theorem valid_open : IsOpen {z | A.Valid z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact ((A.pos_reg.continuous.continuousAt.eventually
    ((chartAt (Vec d) p).open_target.mem_nhds hz.1)).and
    (A.regular.continuous.continuousAt.eventually hz.2.eventually_nhds))

theorem still (t : ℝ) : A.tr ((x,0),t) = (x,0) := by
  apply A.motion.fixed
  rw [(A.motion.same _ (mem_singleton _)).eq_of_nhds]
  simp [spray,gamma]

theorem small (K : Set ℝ) (hk : IsCompact K) :
    ∀ᶠ a in 𝓝 (x,(0:Vec d)), ∀ t ∈ K, A.Valid (a,t) := by
  apply hk.eventually_forall_of_forall_eventually
  intro t _
  apply A.valid_open.mem_nhds
  change A.Valid _
  unfold Valid pos
  rw [A.still]
  exact ⟨A.ok,A.motion.same _ (mem_singleton _)⟩

end Flight

end Rays

end RobustWave
