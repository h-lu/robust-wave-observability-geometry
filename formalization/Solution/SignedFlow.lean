module

public import Solution.CoreRates

/-! Smooth geodesic flow on both sides of zero time at a nonzero initial velocity. -/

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


section
variable {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : E}

theorem whole_segment {P : E × ℝ → Prop} (h : ∀ᶠ z in 𝓝 (b,(0:ℝ)), P z) :
    ∀ᶠ z in 𝓝 (b,(0:ℝ)), ∀ t, |t| ≤ |z.2| → P (z.1,t) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (b,(0:ℝ)) hδ] with z hz
  intro t ht
  apply hb
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at hz ⊢
  exact ⟨hz.1,ht.trans_lt hz.2⟩

theorem straight_constant {f : ℝ → F} (ht : ∀ s, |s| ≤ |t| → HasDerivAt f 0 s) :
    f t = f 0 := by
  rcases le_total 0 t with h|h
  · simpa using constant_rate h (f:=f) (c:=0) fun s hs ↦ ht _ (by
      rw [abs_of_nonneg hs.1,abs_of_nonneg h]; exact hs.2)
  have hh (s) (hs : s ∈ Icc t 0) : HasDerivAt f 0 s :=
    ht _ (by rw [abs_of_nonpos hs.2,abs_of_nonpos h]; exact neg_le_neg hs.1)
  exact (constant_of_has_deriv_right_zero (f:=f)
    (fun s hs ↦ (hh s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hh s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 0 (right_mem_Icc.mpr h)).symm

end

structure Stream (B : Body d X) (p : X) (a₀ : Phase d) where
  ok : a₀.1 ∈ (chartAt (Vec d) p).target
  motion : Run (spray B p) {a₀}

theorem stream [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
    (ha : a₀.1 ∈ (chartAt (Vec d) p).target) : Nonempty (Stream B p a₀) := by
  suffices h : Nonempty (Run (spray B p) {a₀}) from h.elim fun g ↦ ⟨⟨ha,g⟩⟩
  apply run_exists isCompact_singleton
  rintro a (rfl : a = a₀)
  exact (continuousAt_fst.eventually ((chartAt (Vec d) p).open_target.mem_nhds ha)).mono
    (fun _ h ↦ spray_reg hB h)

namespace Stream
variable (A : Stream B p a₀)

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


theorem near : ∀ᶠ z in 𝓝 (a₀,(0:ℝ)), A.Valid z := by
  apply A.valid_open.eventually_mem
  change A.Valid (a₀,0)
  unfold Valid
  rw [A.initial,A.pos_zero]
  exact ⟨A.ok,A.motion.same _ (mem_singleton _)⟩
end Stream

end Rays

end RobustWave
