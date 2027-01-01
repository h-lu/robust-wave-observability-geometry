module

public import Solution.GermInverse

/-! Local shooting for geodesics with two prescribed endpoints in the same coordinate chart. -/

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


def Good (A : Flight B p x) (a : Phase d) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, A.Valid (a,t)

theorem Good.near (h : A.Good a) : ∀ᶠ b in 𝓝 a, A.Good b :=
  isCompact_Icc.eventually_forall_of_forall_eventually
    fun t ht ↦ A.valid_open.mem_nhds (h t ht)

theorem Good.start (h : A.Good a) : a.1 ∈ (chartAt (Vec d) p).target := by
  simpa using (h 0 (left_mem_Icc.mpr zero_le_one)).1

theorem Good.finish (h : A.Good a) : A.pos (a,1) ∈ (chartAt (Vec d) p).target :=
  (h 1 (right_mem_Icc.mpr zero_le_one)).1

theorem Good.zero (h : A.Good (y,0)) (t : ℝ) : A.tr ((y,0),t) = (y,0) := by
  apply A.motion.fixed
  have he := (h 0 (left_mem_Icc.mpr zero_le_one)).2.eq_of_nhds
  rw [A.initial] at he
  simp [he,spray,gamma]

theorem Good.diagonal (h : A.Good (y,0)) : A.endMap (y,0) = (y,y) := by
  simp [endMap,pos,h.zero]

def aim (A : Flight B p x) := Classical.epsilon (Reverses A.endMap (x,0))

theorem origin (A : Flight B p x) : A.Good (x,0) := fun t _ ↦ A.base_valid t

def Close (A : Flight B p x) (a : Phase d) : Prop :=
  A.Good (A.aim a) ∧ A.endMap ∘ A.aim =ᶠ[𝓝 a] id ∧ SmAt A.aim a

theorem Close.eq (h : A.Close a) : A.endMap (A.aim a) = a := h.2.1.eq_of_nhds
theorem Close.fst (h : A.Close a) : (A.aim a).1 = a.1 := by
  have he := congr_arg Prod.fst h.eq
  exact he
theorem Close.last (h : A.Close a) : A.pos (A.aim a,1) = a.2 := congr_arg Prod.snd h.eq

variable [IsManifold (Iₑ d) ∞ X] (A : Flight B p x) (hB : Admissible B)
include hB

theorem aim_spec : Reverses A.endMap (x,0) A.aim := by
  apply Classical.epsilon_spec
  refine inverse (Eventually.of_forall fun _ ↦ A.end_reg.contDiffAt) ⟨?_,?_⟩
  · rintro ⟨u,v⟩ ⟨u',v'⟩ he
    simp [A.end_df hB] at he
    obtain ⟨rfl,he⟩ := he
    exact Prod.ext rfl (add_left_cancel he)
  · rintro ⟨u,v⟩
    exact ⟨(u,v-u),by simp [A.end_df hB]⟩

theorem aim_diag : ∀ᶠ y in 𝓝 x, A.aim (y,y) = (y,0) := by
  have ht : Tendsto (fun y : Vec d ↦ (y,(0:Vec d))) (𝓝 x) (𝓝 (x,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [ht.eventually (A.aim_spec hB).2,ht.eventually A.origin.near] with y hy hh
  rwa [Good.diagonal hh] at hy

theorem aim_self : A.aim (x,x) = (x,0) := (A.aim_diag hB).self_of_nhds

theorem close : ∀ᶠ a in 𝓝 (x,x), A.Close a := by
  have he := (A.aim_spec hB).local
  rw [A.origin.diagonal] at he
  have ht := he.self_of_nhds.2.continuousAt.tendsto
  rw [A.aim_self hB] at ht
  exact (ht.eventually A.origin.near).and he

end Flight

end Rays

end RobustWave
