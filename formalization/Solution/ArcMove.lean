module

public import Solution.WitnessOne
public import Solution.ProjectionOrder

/-! A two-sided chart step carrying the frozen connection jet and the physical wall projection. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart


def chordV (B : Body d X) (p : X) (x v : Vec d) (t : ℝ) :=
  nullV v - (t/2) • kick B p x v

def arc (B : Body d X) (p : X) (z : Site d) (v : Vec d) (t : ℝ) :=
  z + t • chordV B p z.2 v t

@[simp] theorem arc_zero (B : Body d X) (p : X) (z : Site d) (v : Vec d) :
    arc B p z v 0 = z := by simp [arc]

@[simp] theorem chordV_zero (B : Body d X) (p : X) (x v : Vec d) :
    chordV B p x v 0 = nullV v := by simp [chordV]

@[simp] theorem arc_time (B : Body d X) (p : X) (z : Site d) (v : Vec d) (t : ℝ) :
    (arc B p z v t).1 = z.1 + t := by simp [arc,chordV,nullV,kick]

def push (B : Body d X) (p : X) (g : X → X × ℝ) (z : Site d) : ℝ × X :=
  (z.1,project B g ((chartAt (Vec d) p).symm z.2))

def step (B : Body d X) (p : X) (g : X → X × ℝ) (r : ℝ × X) (v : Vec d) (t : ℝ) :=
  push B p g (arc B p (coord p r) v t)

theorem step_time (B : Body d X) (p : X) (g : X → X × ℝ) (r : ℝ × X) (v : Vec d) (t : ℝ) :
    (step B p g r v t).1 = r.1+t := arc_time B p _ v t

theorem step_zero (hs : r.2 ∈ (chartAt (Vec d) p).source) (hm : r.2 ∈ B.D)
    (g : X → X × ℝ) (v : Vec d) : step B p g r v 0 = r := by
  rw [step,arc_zero,push,coord]
  simp only [(chartAt (Vec d) p).left_inv hs,project_mem g hm]

def Walks (B : Body d X) (p : X) (g : X → X × ℝ)
    (S : Set (ℝ × X)) (M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)) (r : ℝ × X) :=
  ∀ᶠ a in 𝓝 (r,(0:ℝ)), a.1 ∈ S → ∀ v, gForm B p (chartAt (Vec d) p a.1.2) v v = 1 →
    (a.1,step B p g a.1 v a.2,step B p g a.1 v (-a.2)) ∈ M a.2

variable {A : Type*} [TopologicalSpace A] {u₀ : A} {j₀ : A → Site d}
    {v₀ : A → Vec d} {t₀ : A → ℝ}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem chordV_cont (hj : ContinuousAt j₀ u₀) (hx : (j₀ u₀).2 ∈ (chartAt (Vec d) p).target)
    (hv : ContinuousAt v₀ u₀) (ht : ContinuousAt t₀ u₀) :
    ContinuousAt (fun w ↦ chordV B p (j₀ w).2 (v₀ w) (t₀ w)) u₀ :=
  (continuousAt_const.prodMk_nhds hv).sub ((ht.div_const _).smul
    (continuousAt_const.prodMk_nhds (hB.gamma_cont hj.snd hx hv hv)))

theorem arc_cont (hj : ContinuousAt j₀ u₀) (hx : (j₀ u₀).2 ∈ (chartAt (Vec d) p).target)
    (hv : ContinuousAt v₀ u₀) (ht : ContinuousAt t₀ u₀) :
    ContinuousAt (fun w ↦ arc B p (j₀ w) (v₀ w) (t₀ w)) u₀ :=
  hj.add (ht.smul (chordV_cont hB hj hx hv ht))

theorem push_reg (hg : Agrees B g) (hz : z.2 ∈ (chartAt (Vec d) p).target)
    (hm : (decode p z).2 ∈ B.D) :
    ∀ᶠ a in 𝓝 z, ContinuousAt (push B p g) a ∧ (push B p g a).2 ∈ B.D := by
  filter_upwards [(decode_regular hz).continuousAt.snd.eventually (hg.reg hB hm),target_near hz]
    with w hw ht
  exact ⟨continuousAt_fst.prodMk_nhds
    (hw.1.tendsto.comp (decode_regular ht).continuousAt.snd.tendsto),hw.2⟩

end Rays

end RobustWave
