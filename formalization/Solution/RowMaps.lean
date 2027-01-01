module

public import Solution.StackedRows

/-! Row maps on the common space of compatible germs and the equivalence obtained from a right inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
variable {m : ℕ} (P : Model d) (L : Directions d m)


variable {P} {s t : Stack d} {a' b' : Vec d → ℝ}

theorem Link.one_sub (h : Link P r x a b) (h' : Link P r x a' b') :
    P.one (a-a') (b-b') = P.one a b - P.one a' b' := by
  rw [Model.one,P.op_sub h.reg h'.reg]
  unfold Model.one
  abel

theorem Link.one_smul (h : Link P r x a b) (c : ℝ) :
    P.one (c • a) (c • b) = c • P.one a b := by
  rw [Model.one,P.op_smul h.reg,Model.one,smul_sub]

theorem Link.smooth (h : Link P r x a b) : Sm (P.one a b) := P.one_reg h.reg h.next

theorem Proper.deep_sub (h : Proper P r x s) (h' : Proper P r x t) :
    deep P L (s-t) x = deep P L s x - deep P L t x := by
  simp only [deep,Model.two,Prod.fst_sub,Prod.snd_sub,L.long_sub h.position.reg h'.position.reg,
    L.short_sub h.velocity.reg h'.velocity.reg,h.position.one_sub h'.position,
    h.again.one_sub h'.again,h.velocity.one_sub h'.velocity,
    P.op_sub h.position.smooth h'.position.smooth,L.short_sub h.position.smooth h'.position.smooth,
    Pi.sub_apply]
  simp only [Prod.mk_sub_mk,Prod.mk.injEq,true_and,and_true]
  abel

theorem Proper.deep_smul (h : Proper P r x s) (c : ℝ) :
    deep P L (c • s) x = c • deep P L s x := by
  simp only [deep,Model.two,Prod.smul_fst,Prod.smul_snd,L.long_scale h.position.reg,
    L.short_scale h.velocity.reg,h.position.one_smul,h.again.one_smul,h.velocity.one_smul,
    P.op_smul h.position.smooth,L.short_scale h.position.smooth,smul_sub,Pi.sub_apply,Pi.smul_apply,
    Prod.smul_mk]

theorem Proper.raw_sub (h : Proper P r x s) (h' : Proper P r x t) (hr : Sm r) :
    raw r (s-t) x = raw r s x - raw r t x := by
  simp only [raw,Prod.fst_sub,Prod.snd_sub,mul_sub,Prod.mk_sub_mk,
    Directions.long_sub _ (times hr h.position.reg) (times hr h'.position.reg),
    Directions.short_sub _ (times hr h.velocity.reg) (times hr h'.velocity.reg)]

theorem Proper.raw_smul (h : Proper P r x s) (hr : Sm r) (c : ℝ) :
    raw r (c • s) x = c • raw r s x := by
  simp only [raw,Prod.smul_fst,Prod.smul_snd,mul_smul_comm,Prod.smul_mk,
    Directions.long_scale _ (times hr h.position.reg),Directions.short_scale _ (times hr h.velocity.reg)]

def bySub {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E → F) (hs : ∀ a b, f (a-b) = f a - f b) (hc : ∀ c a, f (c • a) = (c:ℝ) • f a) :
    E →ₗ[ℝ] F where
  toFun := f
  map_add' a b := by
    rw [← sub_neg_eq_add,← neg_one_smul ℝ b,hs,hc,neg_one_smul,sub_neg_eq_add]
  map_smul' := hc

variable (P)
def deepMap (hr : Sm r) (x : V) : strata P hr x →ₗ[ℝ] Deep m :=
  bySub (fun s ↦ deep P L s.val x) (fun s t ↦ Proper.deep_sub L s.property t.property)
    (fun c s ↦ Proper.deep_smul L s.property c)

def rawMap (hr : Sm r) (x : V) : strata P hr x →ₗ[ℝ] Initial d :=
  bySub (fun s ↦ raw r s.val x) (fun s t ↦ Proper.raw_sub s.property t.property hr)
    (fun c s ↦ Proper.raw_smul s.property hr c)

theorem recover {hr : Sm r} (hd : d = m+1) (hn : r x ≠ 0)
    (E : Deep m →ₗ[ℝ] strata P hr x) (he : ∀ a, deepMap P L hr x (E a) = a)
    (s : strata P hr x) :
    rawMap P hr x (E (deepMap P L hr x s)) = rawMap P hr x s := by
  let A := rawMap P hr x
  let B := deepMap P L hr x
  have hi (s t : strata P hr x) (h : A s = A t) : B s = B t := by
    rw [← sub_eq_zero,← map_sub]
    exact Proper.kernel L (s-t).property hr hn (show A (s-t) = 0 by rw [map_sub,h,sub_self])
  have hh : Function.Injective (A.comp E) := fun a b h ↦
    (he a).symm.trans ((hi (E a) (E b) h).trans (he b))
  have hh' : Module.finrank ℝ (Deep m) = Module.finrank ℝ (Initial d) := hd ▸ (dim m).symm
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh').mp hh (A s)
  rw [show deepMap P L hr x s = a from (hi _ _ ha).symm.trans (he a)]
  exact ha

end Recovery

end RobustWave
