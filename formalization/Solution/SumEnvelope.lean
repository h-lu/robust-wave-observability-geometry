module

public import Solution.SlopeContacts

/-! Quadratic sup convolution on a compact set. A tilted quadratic is kept separate from the separable envelope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}


abbrev Bi (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def sym (R : Bi E) := R + R.flip

def entry (p : E →L[ℝ] ℝ) (A : Bi E) (x z : E) := -p z - A (z-x) (z-x)

def env (S : Set E) (p : E →L[ℝ] ℝ) (A : Bi E) (x : E) :=
  sSup (entry p A x '' S)

def tilted (S : Set E) (p : E →L[ℝ] ℝ) (A R : Bi E) (x : E) :=
  env S p A x - R x x

variable {A R : Bi E}

theorem entry_reg (p : E →L[ℝ] ℝ) (A : Bi E) : Continuous (Function.uncurry (entry p A)) := by
  unfold Function.uncurry entry
  fun_prop

theorem env_reg (hs : IsCompact S) (p : E →L[ℝ] ℝ) (A : Bi E) :
    Continuous (env S p A) :=
  hs.continuous_sSup (entry_reg p A)

theorem env_max (hs : IsCompact S) (h₀ : (0:E) ∈ S) (p : E →L[ℝ] ℝ) (A : Bi E) (x : E) :
    ∃ z ∈ S, env S p A x = entry p A x z := by
  have hc : Continuous (entry p A x) := by unfold entry; fun_prop
  exact (hs.image hc).sSup_mem ⟨_,mem_image_of_mem _ h₀⟩ |>.imp fun _ hz ↦
    ⟨hz.1,hz.2.symm⟩

theorem env_ge (hs : IsCompact S) {z : E} (hz : z ∈ S) (p : E →L[ℝ] ℝ) (A : Bi E) (x : E) :
    entry p A x z ≤ env S p A x :=
  le_csSup (hs.image (show Continuous (entry p A x) by unfold entry; fun_prop)).bddAbove
    (mem_image_of_mem _ hz)

theorem sq_bound (R : Bi E) (x : E) : R x x ≤ ‖R‖*‖x‖^2 := by
  rw [sq,←mul_assoc]
  exact (le_abs_self _).trans (R.le_opNorm₂ x x)

theorem tilted_lower (hs : IsCompact S) (h₀ : (0:E) ∈ S) (p : E →L[ℝ] ℝ) (A R : Bi E)
    (x : E) : ∃ q : E →L[ℝ] ℝ, ∀ y, -(‖A‖+‖R‖)*‖y-x‖^2 ≤
      tilted S p A R y - tilted S p A R x - q (y-x) := by
  obtain ⟨z,hz,he⟩ := env_max hs h₀ p A x
  refine ⟨sym A (z-x) - sym R x,?_⟩
  intro y
  unfold tilted
  rw [he]
  have hy := env_ge hs hz p A y
  have hu := sq_bound A (y-x)
  have hv := sq_bound R (y-x)
  simp only [entry,sym,sub_apply,add_apply,ContinuousLinearMap.flip_apply,map_sub] at *
  linarith

theorem env_transfer (hs : IsCompact S) {z : E}
    (he : env S p A x = entry p A x z) {k : E} (hk : z + k ∈ S) :
    -p k ≤ env S p A (x+k) - env S p A x := by
  have h := env_ge hs hk p A (x+k)
  rw [he]
  unfold entry at *
  rw [add_sub_add_right_eq_sub,map_add] at h
  linarith

theorem rect_env {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set F} (hs : IsCompact S) (ht : IsCompact T) (h₀ : (0:E) ∈ S) (h₁ : (0:F) ∈ T)
    (p : (E × F) →L[ℝ] ℝ) (A : Bi (E × F))
    (ha : ∀ x y, A (x,y) (x,y) = A (x,0) (x,0) + A (0,y) (0,y))
    (x y : E × F) :
    env (S ×ˢ T) p A x + env (S ×ˢ T) p A y =
      env (S ×ˢ T) p A (x.1,y.2) + env (S ×ˢ T) p A (y.1,x.2) := by
  have hst := hs.prod ht
  have hne : (0:E × F) ∈ S ×ˢ T := ⟨h₀,h₁⟩
  have h (x y : E × F) :
      env (S ×ˢ T) p A x + env (S ×ˢ T) p A y ≤
      env (S ×ˢ T) p A (x.1,y.2) + env (S ×ˢ T) p A (y.1,x.2) := by
    obtain ⟨⟨a,b⟩,⟨ha',hb⟩,ha₁⟩ := env_max hst hne p A x
    obtain ⟨⟨c,d⟩,⟨hc,hd⟩,hc₁⟩ := env_max hst hne p A y
    rw [ha₁,hc₁]
    refine le_trans ?_ (add_le_add (env_ge hst (z:=(a,d)) ⟨ha',hd⟩ p A _)
      (env_ge hst (z:=(c,b)) ⟨hc,hb⟩ p A _))
    obtain ⟨u,v⟩ := x
    obtain ⟨w,r⟩ := y
    have hp : p (a,b)+p (c,d) = p (a,d)+p (c,b) := by
      rw [← map_add,←map_add]; simp [add_comm]
    simp only [entry,Prod.mk_sub_mk]
    rw [ha (a-u) (b-v),ha (c-w) (d-r),ha (a-u) (d-r),ha (c-w) (b-v)]
    linarith
  exact le_antisymm (h x y) (h (x.1,y.2) (y.1,x.2))

end Sums

end RobustWave
