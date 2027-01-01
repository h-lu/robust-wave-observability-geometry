module

public import Solution.ShiftCylinder

/-! Concatenation across an interface with one shared, already rounded mode. There is equality of the two extensions in a neighborhood of the interface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}


variable {t D : ℝ} {q' : Tone}

def glue (w l : ℝ) (u v : Cyl → ℝ) (x : Cyl) :=
  if x.1 ≤ w then u x else rebase w l v x

theorem glue_period (hu : Repeats P u) (hv : Repeats P v) (w l : ℝ) :
    Repeats P (glue w l u v) := by
  intro i j x
  have e : (x+period P i j).1 = x.1 := by simp [period]
  simp only [glue,e,hu i j _,rebase_period hv w l i j _]

namespace Segment
variable (U : Segment R d P A B w l p q u)
  (V : Segment (R+d*w) d P A B t D q q' v)
include U V

theorem glued_left (hx : x.1 ≤ w) : glue w l u v =ᶠ[𝓝 x] u := by
  obtain ⟨a,ha,h₁⟩ := U.stop
  obtain ⟨b,hb,h₂⟩ := V.start
  filter_upwards [continuous_fst.continuousAt.eventually
    (gt_mem_nhds (show x.1 < w+b by linarith))] with y hy
  unfold glue
  split
  · rfl
  next h =>
    have e : v (move w y) = q.model 0 0 (move w y) := h₂ _ (by
      change y.1 < w + b at hy
      change y.1 - w < b
      linarith)
    have hu := h₁ y (by linarith)
    calc
      rebase w l v y = rebase w l (q.model 0 0) y :=
        congrArg (Real.exp (-l) * ·) e
      _ = u y := by rw [rebase_model,add_zero,add_zero,hu]

omit U V in
theorem glued_right (hx : w < x.1) : glue w l u v =ᶠ[𝓝 x] rebase w l v := by
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact ite_eq_right (not_le.mpr hy)

theorem append : Segment R d P A B (w+t) (l+D) p q' (glue w l u v) := by
  refine ⟨add_pos U.pos V.pos,?_,glue_period U.period V.period _ _,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases le_or_gt x.1 w with h|h
    · exact U.smooth.contDiffAt.congr_of_eventuallyEq (U.glued_left V h)
    · exact (rebase_reg V.smooth _ _).contDiffAt.congr_of_eventuallyEq (glued_right h)
  · intro x hx
    rcases le_or_gt x.1 w with h|h
    · exact (U.eqn _ ⟨hx.1,h⟩).congr (U.glued_left V h)
    · have hm : (move w x).1 ∈ Icc 0 t := ⟨sub_nonneg.mpr h.le,by
        change x.1 - w ≤ _
        linarith only [hx.2]⟩
      have e := V.eqn _ hm
      rw [show R+d*w+d*(move w x).1 = R+d*x.1 by unfold move; dsimp; ring] at e
      exact (e.rebase V.smooth l).congr (glued_right h)
  · obtain ⟨a,ha,h⟩ := U.start
    refine ⟨min a w,lt_min ha U.pos,fun x hx ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
    rw [glue,ite_eq_left h₂.le,h _ h₁]
  · obtain ⟨a,ha,h⟩ := V.stop
    refine ⟨min a t,lt_min ha V.pos,fun x hx ↦ ?_⟩
    have he := h (move w x) (by change _ < x.1-w; linarith [min_le_left a t])
    have h' : w < x.1 := by linarith [min_le_right a t]
    calc
      glue w l u v x = rebase w l v x := ite_eq_right h'.not_ge
      _ = rebase w l (q'.model D t) x := congrArg (Real.exp (-l) * ·) he
      _ = _ := congrFun (rebase_model _ _ _ _ _) _

end Segment

theorem Run.append {b c : ℝ} (U : Run R d P A B w l p q b)
    (V : Run (R+d*w) d P A B t D q q' c) :
    Run R d P A B (w+t) (l+D) p q' b := by
  obtain ⟨m,hm,u,hu,hb,he⟩ := U
  obtain ⟨n,hn,v,hv,_⟩ := V
  refine ⟨m+n,add_le_add hm hn,_,hu.append hv,
    hb.trans (le_add_of_nonneg_right hv.pos.le),fun y hy ↦ ?_⟩
  rw [glue,ite_eq_left (by linarith [hu.pos] : y.1 ≤ w),he y hy]

end Layers

end RobustWave
