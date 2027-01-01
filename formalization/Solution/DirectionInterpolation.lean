module

public import Solution.CompareCauchy

/-! Quadratic interpolation in arbitrary independent moving directions, including the tangential ones. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Directions

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays.Divide
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k : ℕ} {F G W : H → Vec d → ℝ} {p : H}
variable {m : ℕ} (L : Directions d m)


def Free (x : V) := ∀ a : Fin m → ℝ, ∃ q : V →L[ℝ] ℝ, ∀ i, q (L.D i x) = a i

theorem standard_free (x : V) : (standard d).Free x := by
  intro a
  exact ⟨innerSL ℝ (WithLp.toLp 2 a),fun i ↦ by
    change ⟪WithLp.toLp 2 a,e i⟫ = _
    simp [axis,EuclideanSpace.inner_single_right]⟩

variable {L}
theorem Free.short (h : L.Free x) (a : Short m) :
    ∃ f, Sm f ∧ L.short f x = a := by
  obtain ⟨q,hq⟩ := h a.2
  refine ⟨fun y ↦ q y + (a.1-q x),q.contDiff.add contDiff_const,Prod.ext (by simp [Directions.short])
    (funext fun i ↦ ?_)⟩
  exact (DFunLike.congr_fun ((q.hasFDerivAt (x:=x)).add_const _).fderiv _).trans (hq i)

variable (L)

theorem act_sum {α : Type*} {s : Finset α} {U : α → V → ℝ}
    (hu : ∀ a, Sm (U a)) (i) :
    L.act i (∑ a ∈ s, U a) = ∑ a ∈ s, L.act i (U a) := by
  funext x
  simpa only [Finset.sum_apply,act] using congrFun (δ_sum (s:=s) hu (L.D i x)) x

theorem act_mul (hf : Sm f) (hg : Sm g) (i) :
    L.act i (f*g) = f * L.act i g + g * L.act i f :=
  funext fun _ ↦ congrFun (δ_mul hf hg _) _

theorem act_add (hf : Sm f) (hg : Sm g) (i) : L.act i (f+g) = L.act i f + L.act i g :=
  funext fun _ ↦ congrFun (δ_add hf hg _) _

theorem act_act (hf : Sm f) (hg : Sm g) (hx : f x = 0) (hy : g x = 0) (i j) :
    L.act i (L.act j (f*g)) x = L.act i f x * L.act j g x + L.act i g x * L.act j f x := by
  rw [L.act_mul hf hg,L.act_add (times hf (L.act_reg hg _)) (times hg (L.act_reg hf _)),
    L.act_mul hf (L.act_reg hg _),L.act_mul hg (L.act_reg hf _)]
  simp [hx,hy,mul_comm]

variable {L}
theorem Free.square (h : L.Free x) (A : Sym2 (Fin m) → ℝ) :
    ∃ f, Sm f ∧ L.short f x = 0 ∧ ∀ i j, L.act i (L.act j f) x = A s(i,j) := by
  choose u hu he using fun k ↦ h.short (0,fun i ↦ if i = k then 1 else 0)
  choose v hv ht using fun k ↦ h.short (0,fun i ↦ A s(k,i)/2)
  have eu (k) : u k x = 0 := congrArg Prod.fst (he k)
  have ev (k) : v k x = 0 := congrArg Prod.fst (ht k)
  have gu (k i) : L.act i (u k) x = if i = k then 1 else 0 := congrFun (congrArg Prod.snd (he k)) i
  have gv (k i) : L.act i (v k) x = A s(k,i)/2 := congrFun (congrArg Prod.snd (ht k)) i
  have hm (k) := times (hu k) (hv k)
  refine ⟨_,total (s:=Finset.univ) hm,Prod.ext ?_ (funext fun i ↦ ?_),fun i j ↦ ?_⟩
  · simp [Directions.short,eu]
  · simp [Directions.short,L.act_sum hm,L.act_mul (hu _) (hv _),eu,ev]
  rw [L.act_sum hm,L.act_sum (fun k ↦ L.act_reg (hm k) j)]
  simp only [Finset.sum_apply,L.act_act (hu _) (hv _) (eu _) (ev _),gu,gv,
    Finset.sum_add_distrib,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul]
  simp [Sym2.eq_swap (a:=j) (b:=i)]

theorem Free.long (h : L.Free x) (a : Long m) : ∃ f, Sm f ∧ L.long f x = a := by
  obtain ⟨u,hu,he⟩ := h.short a.1
  obtain ⟨v,hv,ht,hh⟩ := h.square ((L.long u x).2-a.2)
  have hi : L.long v x = (0,(L.long u x).2-a.2) := by
    apply Prod.ext ht
    apply funext
    apply Sym2.ind
    intro i j
    change (L.act i (L.act j v) x + L.act j (L.act i v) x)/2 = _
    rw [hh,hh,Sym2.eq_swap (a:=j) (b:=i)]
    ring
  refine ⟨_,less hu hv,?_⟩
  rw [L.long_sub hu hv,hi]
  exact Prod.ext ((sub_zero _).trans he) (sub_sub_cancel ..)

end Recovery.Directions

end RobustWave
